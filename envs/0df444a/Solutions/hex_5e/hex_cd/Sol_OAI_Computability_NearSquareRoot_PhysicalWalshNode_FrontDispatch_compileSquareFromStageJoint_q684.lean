-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.compileSquareFromStageJoint_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:03:49.980508+00:00
-- url     : https://prove2.me/submissions/b286b8b2-7c39-40c6-8367-8d399d863f24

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
import Mathlib.Analysis.Normed.Operator.LinearIsometry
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
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_b6.hex_78.Def_OAIQ684N028
import Theorems.hex_f2.hex_27.Thm_OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_primrec_dimensions_q684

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

variable (A W : ℕ)

/-- The active size of the physical grid at a nonbase node is exactly the
number of address bits written in its compact descriptor. -/
theorem grid_width (a : ℕ) (s : Shape) (hs : 0 < s.level) :
    KernelScaleBank.width (coords a W) s = grow (a+1) s.level := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  change (a+1)*(2*(a+1)^(s.level-1)) = 2*(a+1)^s.level
  rw [hj,Nat.succ_sub_one, pow_succ]; ring

end PhysicalWalshNode.Header

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a child descriptor with literal arity, batch and axis inputs

One polynomial descriptor command reads its three parameters from the tape.
The input carries the active bit count in unary, bounding the smaller child
bit count that will be used as the exponent in the spectator lengths.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh PhysicalWalshNode

private theorem key : regime.Has input := regime.self

private theorem arity : Realizes regime fun t => t.a+1 := key.ez (Easy.fst.compose Easy.fst)
private theorem wire : regime.Has descriptor := key.ez Easy.snd

private theorem level : Realizes regime fun t => t.shape.level := wire.ez (Easy.fst.compose Easy.fst)
private theorem active : Realizes regime fun t => grow (t.a+1) t.shape.level :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
private theorem width : Realizes regime fun t => t.shape.w+1 :=
  wire.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
private theorem prefFigure : Figure regime fun t => t.shape.pref :=
  ⟨_,wire.ez (Easy.snd.compose Easy.fst),fun t => Header.binary_value t.shape.pref⟩
private theorem suffix : Figure regime fun t => t.shape.suff :=
  ⟨_,wire.ez (Easy.snd.compose Easy.snd),fun t => Header.binary_value t.shape.suff⟩

private theorem predLevel : Realizes regime (fun t => t.shape.level-1) := level.minused (Realizes.fix 1)

private theorem childBits : Realizes regime fun t => grow (t.a+1) (t.shape.level-1) := by
  have formula : Figure regime (fun t => grow (t.a+1) (t.shape.level-1)) :=
    (Figure.natural 2).multiplied ((Figure.of_spoken arity).repeated predLevel)
  have d : Dom regime.scale (fun t => size (tally (grow (t.a+1) t.shape.level))) := Regime.Small.extent active
  apply formula.pay (d.mono ?_)
  intro t
  have hA : 1 ≤ t.a+1 := by omega
  have hle := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hA (Nat.sub_le t.shape.level 1))
  simp only [size_tally,tally_length]; unfold grow; omega

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective source specialization of the recursive descriptor command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Strip PhysicalWalshNode CommonRegisters GeneratorSyntax
open KernelEffectiveFamily Filter

private theorem supply {R : ℕ} (hr : 3 ≤ R) :
    Family R (fun k : Control => fun w : Header.Wire => (params k.1 k.2.1 k.2.2,w)) :=
  Family.pair hr (Family.pair hr (Family.tally (by omega) _ Computable.fst)
    (Family.pair hr (Family.tally (by omega) _ (Computable.fst.comp Computable.snd))
      (Family.tally (by omega) _ (Computable.snd.comp Computable.snd)))) Family.identity

/-- The same register cutoff and polynomial degree apply to the full
parameterized compact descriptor generator, including its literal prelude_. -/
theorem configuredWith {H : Type} [Codec H] (f : World → H) (hf : regime.Has f) : ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧
    Effective ltr c ∧ (∀ k, Within R (c k)) ∧ ConfiguredWith f d c := by
  have ext : Dom regime.scale (fun t => size (f t)) := Regime.Small.extent hf
  obtain ⟨clock,dt,body,K,hbody⟩ := hf
  obtain ⟨d,C,bound⟩ := dt.add ext
  obtain ⟨R,hr,hreg⟩ := ((eventually_ge_atTop 3).and (RegisterSelect.within_eventually body)).exists
  obtain ⟨pre,he,hpre⟩ := supply hr
  refine ⟨R,d+1,fun k => (pre k).join body,by omega,he.join (effective_const ltr body),
    fun k => ⟨(hpre k).1,hreg⟩,?_⟩
  intro a W ax
  let k : Control := (a+1,W,ax.val)
  obtain ⟨B,hB⟩ := (hpre k).2
  let P := size (params (a+1) W ax.val)+2
  let D := C*P^d
  refine ⟨B+K*(D+1)+D+2,fun s => ?_⟩
  let t : World := ⟨a,W,ax,s⟩
  let N := Header.scale (a+1) s+1
  have npos : 0 < N := Nat.succ_pos _
  have qpos : 1 ≤ N^(d+1) := Nat.one_le_pow _ _ npos
  have nle : N ≤ N^(d+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right npos (by omega : 1 ≤ d+1)
  have inp : regime.scale t+1 ≤ P*N := by
    change size (params (a+1) W ax.val) + Header.scale (a+1) s +1+1 ≤
      (size (params (a+1) W ax.val)+2)*(Header.scale (a+1) s+1)
    rw [Nat.mul_succ,Nat.add_mul]; omega
  have caps : clock t + size (f t) ≤ D*N^(d+1) := by
    have h := (bound t).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left inp d))
    rw [mul_pow,← Nat.mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right npos (by omega)))
  have timeGen : K*(clock t+1) ≤ (K*(D+1))*N^(d+1) := by
    rw [Nat.mul_assoc,Nat.succ_mul]
    exact Nat.mul_le_mul_left K (by omega)
  have timePre := Nat.mul_le_mul_left B nle
  constructor
  · intro env r
    have first := hB (Header.wire (a+1) s) env r
    have bod := hbody t env r
    apply (first.join bod).mono
    change B*N + K*(clock t+1)+2 ≤ (B+K*(D+1)+D+2)*N^(d+1)
    simp only [Nat.add_mul]; omega
  · change size (f t) ≤ (B+K*(D+1)+D+2)*N^(d+1)
    simp only [Nat.add_mul]; omega

end PhysicalWalshCompileChild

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
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrameScan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Changing a serialized Walsh bank's shape header during a linear scan

The original descriptor is retained while a temporary field controls the
stream transform. A second expanded header accompanies the resulting bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Space

variable {I H K G A B : Type} [Codec H] [Codec K] [Codec G] [Codec A] [Codec B]
  {V : I → ℕ} {q r : I → Tree}

private theorem toCarries (h : BoundedTask V V q r) : Carries (fun i => (V i:ℝ)+1) q r := by
  obtain ⟨C,cap⟩ := h.endpointSize
  refine ⟨Sized.natural h.forget,C,fun i => ?_⟩
  change ((q i).count : ℝ) ≤ C * ((V i : ℝ)+1)
  exact_mod_cast (le_max_left ..).trans (cap i)

private theorem ofCarries (h : Carries (fun i => (V i:ℝ)+1) q r) : BoundedTask V V q r := by
  obtain ⟨D,cap⟩ := h.small
  have c : Task (fun i => V i + 1) q r := by
    simpa only [← Nat.cast_add_one, Nat.ceil_natCast] using h.runs.release
  apply (BoundedTask.of_time c).bound 2 (D+2) <;> intro i
  · omega
  · have hc := cap i
    change ((q i).count : ℝ) ≤ D * ((V i : ℝ)+1) at hc
    have z : (q i).count ≤ D*(V i+1) := by exact_mod_cast hc
    rw [Nat.add_mul]; omega

variable (h : I → H) (k : I → K) (g : I → G) (a : I → A) (b : I → B)
  (cuts : BoundedTask V V (send ∘ h) (send ∘ k)) (grid : BoundedTask V V (send ∘ h) (send ∘ g))
  (transform : BoundedTask V V (fun i => send (k i,a i)) (fun i => send (k i,b i)))

include cuts grid transform

set_option maxHeartbeats 1200000 in
/-- Lift a header-preserving stream transform to a descriptor input. Both
physical header programs and the scan run on the same fixed machine. -/
theorem framePrepare : BoundedTask V V (fun i => send (h i,a i))
    (fun i => send ((g i,h i),b i)) := by
  let v i := (V i:ℝ)+1
  have ck := toCarries cuts
  have cg := toCarries grid
  have ct := toCarries transform
  have keep := Carries.idles cg.budget cg.small
  have keys := ck.twice (cg.twice keep)
  have av := (show Volume v (fun i => Tree.fork (send (k i)) (send (a i))) from ct.small).right
  have initial : Carries v (fun i => send (h i,a i)) (fun i => send ((k i,g i,h i),a i)) := keys.first av
  let prepare (z : (K × G × H) × A) := ((z.1.1,z.2),z.1.2)
  let finish (z : (K × B) × (G × H)) := (z.2,z.1.2)
  have ep : Easy prepare := ((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd)
  have ef : Easy finish := Easy.snd.pair (Easy.fst.compose Easy.snd)
  have opening : Carries v (fun i => send (h i,a i)) (fun i => send ((k i,a i),g i,h i)) :=
    initial.chain (Carries.func initial.budget initial.out prepare ep)
  have run : Carries v (fun i => send (h i,a i)) (fun i => send ((k i,b i),g i,h i)) :=
    opening.chain (ct.first (cg.out.fork cg.small cg.budget))
  have close := run.chain (Carries.func run.budget run.out finish ef)
  exact ofCarries close

end PhysicalWalsh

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

/-- Compact outputs carry no separate output-length charge. -/
theorem configured {f : World → Z} (h : regime.Has f) :
    ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧ Effective ltr c ∧ (∀ k, Within R (c k)) ∧
      Configured f (fun _ => 0) d c := by
  obtain ⟨t,small,body⟩ := h
  exact specialize t (fun _ => 0) small (by simpa using body)

/-- The degree for lengths of compact emitted descriptors also works for every
choice of the five template constants. -/
theorem compact_size {f : World → Z} (h : regime.Has f) : ∃ d : ℕ,
    ∀ (a W : ℕ) (i j : Fin (a+1)) (D : ℕ), ∃ C : ℕ, ∀ (s : Shape),
      let u : World := ⟨a,W,i,j,D,s⟩
      size (f u) ≤ C*(Header.scale (a+1) s+1)^d := by
  obtain ⟨d,K,hK⟩ := Regime.Small.extent h
  refine ⟨d,fun a W i j D => ?_⟩
  let P := size (params (a+1) W i.val j.val D)+2
  refine ⟨K*P^d,fun s => ?_⟩
  let u : World := ⟨a,W,i,j,D,s⟩
  have budget : regime.scale u+1 ≤ P*(Header.scale (a+1) s+1) := by
    change size (params (a+1) W i.val j.val D)+Header.scale (a+1) s+1+1 ≤
      (size (params (a+1) W i.val j.val D)+2)*(Header.scale (a+1) s+1)
    rw [Nat.mul_succ,Nat.add_mul]; omega
  change ((send ∘ f) u).count ≤ K*P^d*(Header.scale (a+1) s+1)^d
  simpa only [mul_pow,Nat.mul_assoc] using
    (hK u).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left budget d))

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryAgenda
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the actual elementary Walsh agenda from runtime parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryAgenda
open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers GeneratorSyntax CommonRegisters

private theorem liftFig (n : World → ℕ) (q : Realizes regime n) {f : World → ℕ} (h : Figure regime f) :
    Figure (signal n q) (fun z : Across n => f z.1) := by
  obtain ⟨v,hv,ok⟩ := h
  exact ⟨_,sendRoof n q _ hv,fun z => ok z.1⟩

/-- One fixed program handles all arities, batch sizes, cutoffs and source
and destination slots. The cutoff is selected independently of the data. -/
theorem generated (n : World → ℕ) (q : Realizes regime n) : regime.Has (agenda n) := by
  apply harvest n q
  let a := arity.minused (Realizes.fix 1)
  let lo := minRealizes (a.minused src) (a.minused dst)
  let hi := maxRealizes (a.minused src) (a.minused dst)
  let r := signal n q
  let b := landing n q _ slot
  let step := floor_ n q
  let l := ((landing n q _ lo).times b).plus step
  let h := ((landing n q _ hi).times b).plus step
  let rem := ((landing n q _ arity).times b).minused (h.plus (Realizes.fix 1))
  let gap := h.minused (l.plus (Realizes.fix 1))
  let pow (v : Across n → ℕ) (pr : Realizes r v) := (Figure.natural 2).repeated pr
  let p := (liftFig n q group).multiplied (pow _ rem)
  let g := pow _ gap
  let tail := (pow _ l).multiplied (liftFig n q suff)
  exact (Header.toBinary p).pair ((Header.toBinary g).pair (Header.toBinary tail))

theorem steps_realizes (trim : Bool) : Realizes regime (steps trim) := by
  cases trim
  · exact slot
  · exact reserve

theorem steps_le (trim : Bool) (u : World) : steps trim u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape := by
  cases trim
  · exact le_rfl
  · exact min_le_left ..

end PhysicalWalshCompileElementaryAgenda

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
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshChildKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed selected addresses of a recursive Walsh child

A child transforms the two bits of its chosen lane in each column. All
other lanes are spectator coordinates shared by the input and output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshKernel

open Finset Matrix KernelPass KernelScaleLayout

/-- The bit order inside an MSF lane is reversed in the packed ordinal's
ordinary low-to-high bit numbering. -/
theorem slots_val (a h : ℕ) (j : Fin (a+1)) (t : Fin h) (b : Fin 2) :
    (slots a h (j,t,b)).val = (a+1)*(2*h)-1-(j.val*(2*h)+(2*t.val+b.val)) := by
  simp [slots, Fin.rev, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]
  omega

end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeXorBits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address bits of an aligned column XOR

The active axis slots occupy consecutive equal-width windows in MSF order.
Their low-to-high offsets are independent of the two spectator ranges. A
column XOR consequently copies an entire masked integer window into another
by bitwise XOR and preserves all other positions, including prefix bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
namespace XorBits
open IntegerMultiplication KernelPass KernelScaleLayout FlatWalshKernel

theorem slots_offset {a h : ℕ} (j : Fin (a+1)) (t : Fin h) (b : Fin 2) :
    (slots a h (j,t,b)).val = offset (2*h) j + (little t b).val := by
  rw [slots_val, Nat.succ_mul]
  have hs : (a-j.val)*(2*h)+j.val*(2*h) = a*(2*h) := by
    rw [← Nat.add_mul, show a-j.val+j.val = a by omega]
  have lt : 2*t.val+b.val < 2*h := by omega
  dsimp only [little,offset]; omega

private theorem zadd (x y : ZMod 2) : decide (x+y=1) = Bool.xor (decide (x=1)) (decide (y=1)) := by
  fin_cases x <;> fin_cases y <;> decide

/-- Retrieve each bit from its physical source without unpacking the kernel
matrix or enumerating masks. -/
theorem rank_window {a h : ℕ} (g : Fin (a+1) × Fin (a+1)) (ne : g.1 ≠ g.2) (x : Addr (a+1) h) :
    (rank (xorColumn g ∘ x)).val = window (offset (2*h) g.2) (offset (2*h) g.1) (2*h) (rank x).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [window_bit]
  by_cases inside : i < (a+1)*(2*h)
  · obtain ⟨⟨j,t,b⟩,eq⟩ := (slots a h).surjective ⟨i,inside⟩
    have he : i = (slots a h (j,t,b)).val := (congrArg Fin.val eq).symm
    rw [he,testBit_rank,testBit_rank]
    have off := slots_offset j t b
    have small := (little t b).isLt
    by_cases target : j = g.1
    · subst j
      have trueSlot : offset (2*h) g.1 ≤ (slots a h (g.1,t,b)).val ∧
          (slots a h (g.1,t,b)).val < offset (2*h) g.1 + 2*h := by omega
      have select : (slots a h (g.1,t,b)).val - offset (2*h) g.1 + offset (2*h) g.2 = (slots a h (g.2,t,b)).val := by
        rw [off,slots_offset]; omega
      simp only [trueSlot,ite_true, if_true,select,testBit_rank,Function.comp_apply,xorColumn,ne,ne_eq,not_false_eq_true,true_and,ite_true,zadd]
    · have gaps := offset_apart target (2*h)
      have falseSlot : ¬(offset (2*h) g.1 ≤ (slots a h (j,t,b)).val ∧
          (slots a h (j,t,b)).val < offset (2*h) g.1 + 2*h) := by omega
      simp [falseSlot,Function.comp_apply,xorColumn,target]
  · have limit : offset (2*h) g.1+2*h ≤ (a+1)*(2*h) := by
      unfold offset; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have no : ¬(offset (2*h) g.1 ≤ i ∧ i < offset (2*h) g.1 + 2*h) := by omega
    rw [ite_eq_right no]
    have power := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_eq_false_of_lt ((rank _).isLt.trans_le power), Nat.testBit_eq_false_of_lt ((rank _).isLt.trans_le power)]

/-- Spectator bits above the active span are preserved even for a prefix range
whose size is not a power of two. -/
theorem window_mod {src dst L K : ℕ} (hsrc : src+L ≤ K) (hdst : dst+L ≤ K) (n : ℕ) :
    n/2^K*2^K + window src dst L (n%2^K) = window src dst L n := by
  have mask (v : ℕ) : (v/2^src)%2^L*2^dst < 2^K := by
    have h := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (v/2^src) (Nat.two_pow_pos L)) (Nat.two_pow_pos dst)
    rw [← pow_add] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have field : window src dst L (n%2^K) < 2^K :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (mask _)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm (n/2^K), Nat.testBit_two_pow_mul_add _ field, window_bit]
  by_cases hi : i<K
  · rw [ite_eq_left hi,window_bit]
    by_cases active : dst ≤ i ∧ i < dst+L
    · have low : i-dst+src < K := by omega
      simp [active,Nat.testBit_mod_two_pow,hi,low]
    · simp [active,hi]
  · have inactive : ¬(dst ≤ i ∧ i < dst+L) := by omega
    simp [hi,inactive,window_bit,Nat.testBit_div_two_pow,Nat.sub_add_cancel (Nat.le_of_not_gt hi)]

/-- Full physical source ordinal. The leading range is retained inside the
quotient, and the possibly nonbinary suffix is restored by multiplication
and remainder after the packed bit operation. -/
theorem xorIndex_eq {a : ℕ} (g : Fin (a+1) × Fin (a+1)) (ne : g.1 ≠ g.2) (s : Shape) (n : ℕ) :
    let L := grow (a+1) (s.level-1)
    xorIndex a g s n = window (offset L g.2) (offset L g.1) L (n/s.suff)*s.suff+n%s.suff := by
  intro L
  let h := (a+1)^(s.level-1)
  let K := (a+1)*(2*h)
  let u := n/s.suff
  let r : Fin (2^K) := ⟨u%2^K,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have within (i : Fin (a+1)) : offset (2*h) i+2*h ≤ K := by
    unfold offset K;rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ (by omega)
  change (u/2^K*2^K+(rank (xorColumn g ∘ address a h r)).val)*s.suff+n%s.suff =
    window (offset (2*h) g.2) (offset (2*h) g.1) (2*h) u*s.suff+n%s.suff
  rw [rank_window g ne,rank_address]
  rw [show r.val=u%2^K from rfl, window_mod (within g.2) (within g.1)]

end XorBits
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named commands for composable flat Walsh routing passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile
open CommonRegisters GeneratorSyntax Filter

theorem exists_kit : ∃ (K : Kit) (R : ℕ), Legal K R := by
  obtain ⟨c,hc⟩ := exists_scanner (show Easy retain from Easy.identity.pair Easy.fst)
  obtain ⟨d,hd⟩ := exists_scanner (Easy.exchange (X := List Dusk.Pair) (Y := Header.Wire))
  obtain ⟨e,he⟩ := exists_scanner (Easy.snd (X := Header.Wire) (Y := List Dusk.Pair))
  obtain ⟨R,hR,rc,rd,re⟩ := ((eventually_gt_atTop 0).and ((RegisterSelect.within_eventually c).and
    ((RegisterSelect.within_eventually d).and (RegisterSelect.within_eventually e)))).exists
  exact ⟨⟨c,d,e⟩,R,hR,rc,rd,re,hc,hd,he⟩

theorem Kit.effective_chain (K : Kit) {J : Type} [Primcodable J] {c d : J → Cmd}
    (hc : Effective ltr c) (hd : Effective ltr d) : Effective ltr (fun j => K.chain (c j) (d j)) :=
  (((effective_const ltr K.save).join (KernelEffectiveFamily.effective_left hc)).join (effective_const ltr K.swap)).join hd

variable {K : Kit} {R M : ℕ}

theorem Legal.within_chain (hk : Legal K R) (le : R ≤ M) {c d : Cmd}
    (hc : Within M c) (hd : Within M d) : Within M (K.chain c d) :=
  ⟨⟨⟨RegisterSelect.within_mono le _ hk.saveReg,KernelEffectiveFamily.within_left (hk.positive.trans_le le) hc⟩,
    RegisterSelect.within_mono le _ hk.swapReg⟩,hd⟩

variable {a W : ℕ} {scan arena : Shape → ℕ}

private theorem finish {I : Type} {u : I → Shape} {q r : I → Tree} {c : Cmd} {cost : ∀ s, arena s ≤ scan s}
    (h : Runs c (meter cost) 0 u q r) : ClosedRuns c (scan ∘ u) (arena ∘ u) q r := by
  obtain ⟨C,hr⟩ := h
  exact ⟨C,fun i env park b hb => by simpa [meter] using hr i env 0 0 trivial park b hb⟩

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (Scans.atInput)

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryGate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A four-lane gate on two physical address bits

With arbitrary prefix, gap and suffix spectators, two pairs of rectangular
cuts expose the four possible bit pairs. Each resulting list keeps the common
spectator order. A fixed finite rewiring followed by the inverse cuts performs
one gate with time and peak storage linear in the encoded rectangle.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ElementaryGate

open IntegerMultiplication Code
open ChildLanes (stream rows)

private theorem easy_side {R : Type} [Codec R] (j : Fin 2) : Easy (@side R j) :=
  (Easy.identity.pair (Easy.const (tally j.val))).compose (Iter.facile [])

private theorem expose_easy {R : Type} [Codec R] : Easy (@expose R) := by
  apply Toom.easy_ofFn
  intro h
  exact ((Easy.fst.compose Easy.snd).pair ((((Easy.fst.compose Easy.fst).pair Easy.snd).compose
    (ChildLanes.split_easy 2)).compose (easy_side h))).compose (ChildLanes.split_easy 2)

private theorem gather_easy {R : Type} [Codec R] : Easy (@gather R) := by
  apply Easy.compose _ (ChildLanes.merge_easy 2)
  apply (Easy.fst.compose Easy.fst).pair
  apply Toom.easy_ofFn
  intro h
  exact ((Easy.fst.compose Easy.snd).pair (Easy.snd.compose (easy_side h))).compose (ChildLanes.merge_easy 2)

private theorem rewire_easy {R : Type} [Codec R] (σ : Bits2 → Bits2) : Easy (@rewire R σ) := by
  apply Toom.easy_ofFn
  intro h
  apply Toom.easy_ofFn
  intro l
  exact (easy_side _).compose (easy_side _)

private theorem middle_easy {R : Type} [Codec R] (σ : Bits2 → Bits2) : Easy (@middle R σ) :=
  (Easy.fst.pair (expose_easy.compose (rewire_easy σ))).compose gather_easy

private theorem length_pg (P G : ℕ) : (pg P G).length = P*G := by
  simp [pg,List.length_flatMap,List.map_const']

private theorem stream_append {R S : Type} (u v : List S) (x : S → Fin 2 → List R) :
    stream (u++v) x = stream u x ++ stream v x := by simp [stream]

private theorem highRow {P G : ℕ} {R : Type} (x : Cell P G R) (h : Fin 2) :
    stream (pg P G) (fun z => x z.1 h z.2) =
      ((List.finRange P).map (fun p => stream (List.finRange G) (x p h))).flatten := by
  let u := List.finRange P
  change stream (u.flatMap _) _ = (u.map _).flatten
  induction u with
  | nil => rfl
  | cons p u ih => simp only [List.flatMap_cons,stream_append,List.map_cons,List.flatten_cons,ih]; simp [stream,List.map_map,Function.comp_def]

private theorem highLength {P G B : ℕ} {R : Type} (x : Cell P G R)
    (len : ∀ p h g l, (x p h g l).length = B) (p : Fin P) (h : Fin 2) :
    (stream (List.finRange G) (x p h)).length = G*2*B := by
  simp [stream,List.length_flatten,List.map_flatten,List.map_map,Function.comp_def,
    len,List.map_const',Nat.mul_assoc,two_mul]

private theorem expose_flat {P G B : ℕ} {R : Type} (x : Cell P G R)
    (len : ∀ p h g l, (x p h g l).length = B) :
    expose (cuts P G B,flat P G x) = quarters x := by
  have hi := ChildLanes.split_stream (List.finRange P) (fun p h => stream (List.finRange G) (x p h))
    (G*2*B) (fun p _ h => highLength x len p h)
  simp only [List.length_finRange] at hi
  unfold expose cuts flat
  simp only [hi,side,rows,MixBankLayout.bank,List.map_ofFn,Iter.entry]
  apply congrArg List.ofFn
  funext h
  dsimp only [Function.comp_apply]
  rw [← highRow]
  simpa only [length_pg] using ChildLanes.split_stream (pg P G) (fun z => x z.1 h z.2)
    B (fun g _ l => len _ _ _ _)

private theorem gather_quarters {P G B : ℕ} {R : Type} (x : Cell P G R)
    (len : ∀ p h g l, (x p h g l).length = B) :
    gather (cuts P G B,quarters x) = flat P G x := by
  have lo (h : Fin 2) := ChildLanes.merge_rows (pg P G) (fun z => x z.1 h z.2)
    B (fun g _ l => len _ _ _ _)
  simp only [length_pg,highRow] at lo
  have hi := ChildLanes.merge_rows (List.finRange P) (fun p h => stream (List.finRange G) (x p h))
    (G*2*B) (fun p _ h => highLength x len p h)
  unfold gather
  simp only [quarters,side,Iter.entry,cuts,lo]
  simpa only [rows,MixBankLayout.bank,List.map_ofFn,List.length_finRange,Function.comp_def,flat] using hi


private theorem middle_flat {P G B : ℕ} {R : Type} (σ : Bits2 → Bits2) (x : Cell P G R)
    (len : ∀ p h g l, (x p h g l).length = B) :
    middle σ (cuts P G B,flat P G x) = flat P G (move σ x) := by
  have perm : rewire σ (quarters x) = quarters (move σ x) := by
    simp only [rewire,quarters,side,rows,MixBankLayout.bank,move,List.map_ofFn,Iter.entry,Function.comp_def]
  simpa only [middle,expose_flat x len,perm] using gather_quarters (move σ x) (fun _ _ _ _ => len _ _ _ _)

private theorem copies_size {R : Type} [Codec R] (n : ℕ) (x : R) :
    size (List.replicate n x) = n*(size x+1)+1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,size_cons,ih,Nat.succ_mul]; omega

/-- The physical gate reads its two cut pairs and the input records. The
two cut pairs and transformed records are returned in the same format. -/
theorem bounded {I R : Type} [Codec R] (σ : Bits2 → Bits2) (P G B : I → ℕ)
    (x : (i : I) → Cell (P i) (G i) R) (lens : ∀ i p h g l, (x i p h g l).length = B i) :
    let src i := flat (P i) (G i) (x i)
    let dst i := flat (P i) (G i) (move σ (x i))
    let h i := header (P i) (G i) (B i)
    let v i := budget (P i) (G i) (B i) (size (src i))
    Space.BoundedTask v v (fun i => send (h i,src i)) (fun i => send (h i,dst i)) := by
  intro src dst h v
  let hi i := List.replicate (P i) (tally (G i*2*B i))
  let lo i := List.replicate (P i * G i) (tally (B i))
  have first := (generate (X := Tally)).on (fun i : I => (h i).1)
  have second := (generate (X := Tally)).on (fun i : I => (h i).2)
  simp only [h,header,tally_length] at first second
  have make := (first.left (fun i => send (h i).2)).compose (second.right (fun i => send (hi i)))
  have through := (make.left (fun i => send (src i))).compose
    ((middle_easy σ).on (fun i => (cuts (P i) (G i) (B i),src i)))
  have core : Task v (fun i => .fork (send (h i)) (send (src i))) (fun i => send (dst i)) := by
    simp only [src,middle_flat σ _ (lens _)] at through
    apply through.bound 30
    intro i
    change (P i+1)*size (tally (G i*2*B i)) + (size (hi i)+(P i*G i+1)*size (tally (B i))) +
      size (cuts (P i) (G i) (B i),src i) + 1 ≤ 30*(v i+1)
    simp only [cuts,hi,size_prod,copies_size,size_tally,tally_length,v,budget]
    ring_nf; omega
  have both := KernelPassMixBanks.preserveHeader (send ∘ h) _ _ _ core
  apply (Space.BoundedTask.of_time both).bound 20 41 <;> intro i
  · change size (h i)+v i+1 ≤ 20*(v i+1)
    simp only [h,header,size_prod,size_tally,tally_length,v,budget]
    ring_nf; omega
  · change size (h i,src i)+(size (h i)+v i)+1 ≤ 41*(v i+1)
    simp only [h,header,size_prod,size_tally,tally_length,v,budget]
    ring_nf; omega

end PhysicalWalsh.ElementaryGate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryOrdinal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical ordinal of a four-lane address-bit gate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ElementaryGate

open IntegerMultiplication Code Space

private theorem div_digit (n k j : ℕ) (hj : j < k) : (n*k+j)/k = n := by
  rw [Nat.mul_comm n k,Nat.mul_add_div (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,Nat.add_zero]

private theorem mod_digit (n k j : ℕ) (hj : j < k) : (n*k+j)%k = j := by
  rw [Nat.mul_comm n k,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem natAction_rank {P G B : ℕ} (σ : Bits2 → Bits2) (p : Fin P) (h : Fin 2) (g : Fin G) (l : Fin 2) (b : Fin B) :
    natAction G B σ (rank G B p h g l b) = rank G B p (σ (h,l)).1 g (σ (h,l)).2 b := by
  simp only [natAction,rank,div_digit _ _ _ b.isLt,mod_digit _ _ _ b.isLt,div_digit _ _ _ l.isLt,
    mod_digit _ _ _ l.isLt,div_digit _ _ _ g.isLt,mod_digit _ _ _ g.isLt,
    div_digit _ _ _ h.isLt,mod_digit _ _ _ h.isLt]

theorem flat_cells {R : Type} (P G B : ℕ) (x : ℕ → R) :
    flat P G (cells P G B x) = (List.range (P*2*G*2*B)).map x := by
  change ChildLanes.stream (List.finRange P) (fun p h => ChildLanes.stream (List.finRange G)
    (fun g l => List.ofFn fun b : Fin B => x (rank G B p h g l b))) = _
  simp_rw [ChildLanes.stream_rect]
  apply List.ext_getElem
  · simp [Nat.mul_assoc]
  · intro t ht hs
    simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]
    apply congrArg x
    let r := G*2*B
    change rank G B (t/r/2) (t/r%2) (t%r/B/2) (t%r/B%2) (t%r%B) = t
    have a := Nat.div_add_mod' (t/r) 2
    have b := Nat.div_add_mod' (t%r/B) 2
    unfold rank
    rw [a]
    calc
      _ = t/r*r + (((t%r/B/2)*2+t%r/B%2)*B+t%r%B) := by dsimp only [r] <;> ring
      _ = t := by rw [b,Nat.div_add_mod',Nat.div_add_mod']

theorem move_cells {R : Type} (P G B : ℕ) (σ : Bits2 → Bits2) (x : ℕ → R) :
    move σ (cells P G B x) = cells P G B (x ∘ natAction G B σ) := by
  funext p h g l
  apply congrArg List.ofFn
  funext b
  exact (congrArg x (natAction_rank σ p h g l b)).symm

/-- Run the two-bit rewiring on the single list used by the Walsh node. -/
theorem boundedOrdinal {I R : Type} [Codec R] (σ : Bits2 → Bits2) (P G B : I → ℕ) (x : I → ℕ → R) :
    let row i (f : ℕ → R) := (List.range (P i*2*G i*2*B i)).map f
    let h i := header (P i) (G i) (B i)
    let V i := budget (P i) (G i) (B i) (size (row i (x i)))
    BoundedTask V V (fun i => send (h i,row i (x i)))
      (fun i => send (h i,row i ((x i) ∘ natAction (G i) (B i) σ))) := by
  simpa only [move_cells,flat_cells] using
    bounded σ P G B (fun i => cells (P i) (G i) (B i) (x i)) (fun _ _ _ _ _ => List.length_ofFn)

end PhysicalWalsh.ElementaryGate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryStages
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial aligned XOR on the physical lane during the elementary sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open PhysicalWalsh
open ElementarySchedule (slotWidth)

theorem address_full {a : ℕ} (src dst : Fin (a+1)) (ne : src ≠ dst) (s : Shape) (n : ℕ) :
    address src dst s (slotWidth (a+1) s) n = xorIndex a (dst,src) s n :=
  (XorBits.xorIndex_eq (dst,src) ne.symm s n).symm

theorem slotWidth_le_scale (a : ℕ) (s : Shape) : slotWidth (a+1) s ≤ Header.scale (a+1) s := by
  have h := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (Nat.succ_pos a) (Nat.sub_le s.level 1))
  change slotWidth (a+1) s ≤ grow (a+1) s.level at h
  rw [Header.scale_exact]; omega

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running consecutive variable-cost pieces on one ordered stream

The command tests the physical agenda for the empty-list constructor. At a
cons it calls the same header-driven piece program, retains the remaining
headers, and tail-calls its own dispatcher. The integral clock sums the
individual piece costs. One arena holds the stream and the outstanding agenda.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Sequence

open IntegerMultiplication Code Space

variable {I H D : Type} [Codec H] [Codec D]

theorem size_drop (l : List H) (j : ℕ) : size (l.drop j) ≤ size l := by
  have h := size_append_right (l.take j) (l.drop j)
  rw [List.take_append_drop] at h
  have hpos := size_pos (l.take j)
  omega

/-- Chronological transfer for a generated finite agenda. The entry state and
result at index `j` may satisfy arbitrary numeric guards at each actual call. -/
theorem walkWith {step : Cmd} (hs : I → List H) (v : I → ℕ → D) (cost : I → ℕ → ℕ) (arena : I → ℕ)
    (room : ∀ i j, j ≤ (hs i).length → size (v i j) ≤ arena i)
    (piece : EffectiveBoundedTask.Runs step (fun z : (i : I) × Fin (hs i).length => cost z.1 z.2)
      (fun z => arena z.1) (fun z => send ((hs z.1).get z.2,v z.1 z.2))
      (fun z => send ((hs z.1).get z.2,v z.1 (z.2.val+1)))) :
    let G i := size (hs i)+arena i
    EffectiveBoundedTask.Runs (walkCmd H D step) (fun i => (G i+1) + ∑ j ∈ Finset.range (hs i).length, (cost i j+G i+1)) G
      (fun i => send (hs i,v i 0)) (fun i => send (v i (hs i).length)) := by
  intro G
  let X := (i : I) × Fin (hs i).length
  let head (z : X) := (hs z.1).get z.2
  let tail (z : X) := (hs z.1).drop (z.2.val+1)
  let p (z : X) := ((head z,tail z),v z.1 z.2)
  let q (z : X) := ((head z,v z.1 (z.2.val+1)),tail z)
  have hop := AgendaOps.compose (AgendaOps.compose (AgendaOps.easy easy_prepare p)
    (AgendaOps.left piece (fun z => send (tail z)))) (AgendaOps.easy easy_finish q)
  have remainingSize (z : X) : size (head z)+size (tail z)+1 ≤ size (hs z.1) := by
    have h := size_drop (hs z.1) z.2
    rwa [List.drop_eq_getElem_cons z.2.isLt,size_cons] at h
  let c := frame H D step
  have core : EffectiveBoundedTask.Runs c (fun z : X => cost z.1 z.2+G z.1) (fun z => G z.1)
      (fun z => send (p z)) (fun z => send (tail z,v z.1 (z.2.val+1))) := by
    apply hop.bound 8 8 <;> intro z
    all_goals
      have pairSize := remainingSize z
      have v0 := room z.1 z.2 z.2.isLt.le
      have v1 := room z.1 (z.2.val+1) z.2.isLt
      have h0 : size (p z) ≤ G z.1 + 2 := by
        simp only [p,size_prod,G]; omega
      have h1 : size (q z) ≤ G z.1 + 2 := by
        simp only [q,size_prod,G]; omega
    · change size (p z)+cost z.1 z.2+size (q z)+1 ≤ _
      omega
    · change max (max (size (p z)+size (p z)) (arena z.1+size (tail z)))
          (size (q z)+size (q z))+1 ≤ _
      dsimp only [G] at h0 h1 ⊢
      omega
  obtain ⟨C,hc⟩ := core
  let B := C+32
  let dep i := B*(G i+1)
  let weight i j := cost i j+G i+1
  let clock i j := G i+1+∑ n ∈ Finset.Ico j (hs i).length, weight i n
  have aux (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
      ∀ j, j ≤ (hs i).length → BoundedFits (body c :: env) (body c)
        (pile 0 (send ((hs i).drop j,v i j)) r) (pile 0 (send (v i (hs i).length)) r)
        (B*clock i j) (base+dep i) (dep i) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      let n := (hs i).length
      have hG : size (v i n) ≤ G i := (room i n le_rfl).trans (Nat.le_add_left ..)
      have spare : G i+3 ≤ dep i := by dsimp only [dep,B]; rw [Nat.add_mul]; omega
      have hc0 : DeckCap (base+dep i) (pile 0 (send (([] : List H),v i n)) r) :=
        (hr.pile 0 _).mono (by change base+size (([] : List H), v i n) ≤ _; simp only [size_prod,size_nil]; omega)
      have hbit := BoundedFits.bit (env:=body c :: env) (c:=fun _ => .pass) (d:=(pack 0).join ((pack 0).join (c.join (.again 0))))
          (b:=false) (BoundedFits.pass (hr.pile 0 _ |>.mono (show base+size (v i n) ≤ base+dep i by omega)))
          hc0.exposeFork (by omega : 1 ≤ dep i)
      have hbase := BoundedFits.pair (c:=fun _ => .pass) hbit hc0 (by omega)
      simp only [List.drop_length,clock,Finset.Ico_self,Finset.sum_empty,Nat.add_zero]
      exact hbase.mono (by dsimp only [B]; rw [Nat.add_mul]; omega) le_rfl le_rfl
    | of_succ j hj ih =>
      let z : X := ⟨i,⟨j,hj⟩⟩
      have hcore := hc z (body c :: env) r base hr
      have reserve : C*(G i+1)+1 ≤ dep i := by dsimp only [dep,B]; rw [Nat.add_mul]; omega
      have hcore' := hcore.mono le_rfl (Nat.add_le_add_left (Nat.le_of_lt reserve) base) le_rfl
      have hjoin := hcore'.join ih.again0 reserve
      obtain ⟨_,_,run⟩ := hcore
      have H : DeckCap (base+dep i) (pile 0 (send (p z)) r) :=
        (show DeckCap _ _ from run.start).mono (Nat.add_le_add_left (Nat.le_of_lt reserve) base)
      have ret₁ := (BoundedFits.pack _ _ r 0 _ (depth:=0) H).join hjoin (by omega)
      have ret₂ := (BoundedFits.pack _ _ _ 0 _ (depth:=0) H.exposeFork).join ret₁ (by omega)
      have nested := BoundedFits.pair (c:=fun _ => .pass) ret₂ H.exposeFork (by omega)
      have res := BoundedFits.pair (c:=fun _ => .pass) nested H (by omega)
      have clockStep : clock i j = clock i (j+1)+weight i j := by
        simp only [clock,Finset.sum_eq_sum_Ico_succ_bot hj (weight i)]; omega
      rw [List.drop_eq_getElem_cons hj]
      apply res.mono _ le_rfl le_rfl
      change 1+(1+(C*(cost i j+G i+1)+(B*clock i (j+1)+1)+2)+2)+2+4+4 ≤ _
      rw [clockStep]
      conv_rhs => rw [Nat.mul_add]
      dsimp only [weight,B]
      rw [Nat.add_mul C 32 (cost i j+G i+1)]
      omega
  refine ⟨B,fun i env r b hb => ?_⟩
  have run := (aux i env r b hb 0 (Nat.zero_le _)).tie
  simp only [List.drop_zero,clock,Nat.Ico_zero_eq_range] at run
  exact run.mono (by dsimp only [weight,B]; conv_rhs => rw [Nat.mul_add,Nat.mul_one]
                     omega) le_rfl le_rfl

theorem walk (hs : I → List H) (v : I → ℕ → D) (cost : I → ℕ → ℕ) (arena : I → ℕ)
    (room : ∀ i j, j ≤ (hs i).length → size (v i j) ≤ arena i)
    (piece : BoundedTask (fun z : (i : I) × Fin (hs i).length => cost z.1 z.2)
      (fun z => arena z.1) (fun z => send ((hs z.1).get z.2,v z.1 z.2))
      (fun z => send ((hs z.1).get z.2,v z.1 (z.2.val+1)))) :
    let G i := size (hs i)+arena i
    BoundedTask (fun i => (G i+1) + ∑ j ∈ Finset.range (hs i).length, (cost i j+G i+1)) G
      (fun i => send (hs i,v i 0)) (fun i => send (v i (hs i).length)) := by
  obtain ⟨step,h⟩ := piece
  exact (walkWith (step:=step) hs v cost arena room h).task

open CommonRegisters GeneratorSyntax

end PhysicalWalsh.Sequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementarySweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Walking the bit-pair schedule on a single physical row

Only one cut pair is expanded at a time. The compact remaining agenda and
the current record row share the same arena throughout all passes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open IntegerMultiplication Code Space PhysicalWalsh Strip Staff Carry
open ElementarySchedule (slotWidth compact pref gap suff)
open ElementaryGate (natAction Bits2)

private theorem relabel {I H K X : Type} [Codec H] [Codec K] [Codec X] (v : I → ℕ)
    (h : I → H) (k : I → K) (x y : I → X)
    (prep : BoundedTask v v (send ∘ h) (send ∘ k))
    (stage : BoundedTask v v (fun i => send (k i,x i)) (fun i => send (k i,y i))) :
    BoundedTask v v (fun i => send (h i,x i)) (fun i => send (h i,y i)) := by
  have body := framePrepare h k k x y prep prep stage
  obtain ⟨C,hC⟩ := body.endpointSize
  let endPacket (z : (K × H) × X) := (z.1.2,z.2)
  have e : Easy endPacket := (Easy.fst.compose Easy.snd).pair Easy.snd
  have close := PhysicalWalshGrid.easyWithin v e (fun i => ((k i,h i),y i)) C
    (fun i => (Nat.le_max_right ..).trans (hC i))
  exact (body.compose close).bound 2 1 (fun _ => by omega) (fun _ => by simp)

variable {a W : ℕ} (src dst : Fin (a+1))

private theorem gate_area {P G B : ℕ} (hp : 0<P) (hg : 0<G) (hb : 0<B) :
    (P+1)*(G+1)*(B+1) ≤ 2*(P*2*G*2*B) := by
  calc
    _ ≤ (2*P)*(2*G)*(2*B) := by gcongr <;> omega
    _ = _ := by ring

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryPrefix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computably truncated aligned XOR

Any physical descriptor program returning a cut at most the slot width can
restrict the sweep to those low positions. Its cut-dependent clock and arena
are common to all source and destination pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open IntegerMultiplication Code Space Staff PhysicalWalsh
open ElementarySchedule (slotWidth)

private theorem charge_prefix (a e C : ℕ) (cut : Shape → ℕ) (s : Shape) (small : cut s ≤ slotWidth (a+1) s) :
    let A := a+1
    let k := Header.scale A s+1
    let L := cut s+1
    let V := (count A s+1)*(s.w+1)
    L*(C*k^e+V+1)+1 ≤ (C+3)*(allowance A (e+1) s+L*V+1) := by
  intro A k L V
  have le : L ≤ k := Nat.succ_le_succ (small.trans (slotWidth_le_scale a s))
  have hk : 1 ≤ k := Nat.succ_pos _
  have top : k ≤ k^(e+1) := by simpa only [pow_one] using (Nat.pow_le_pow_right hk (show 1 ≤ e+1 by omega))
  have cap : k^(e+1) ≤ allowance A (e+1) s := Nat.le_add_left ..
  have hpow : L*(C*k^e) ≤ C*k^(e+1) := calc
    _ ≤ k*(C*k^e) := Nat.mul_le_mul_right _ le
    _ = _ := by rw [pow_succ]; ring
  have hC := Nat.mul_le_mul_left C cap
  have enough := Nat.mul_le_mul_left C (show allowance A (e+1) s ≤ allowance A (e+1) s + L*V+1 by omega)
  rw [Nat.mul_add L _ 1, Nat.mul_add L _ V, Nat.mul_one, Nat.add_mul C 3]
  omega

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryCharge
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging a named compact-agenda prelude_ and its elementary bit passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode

theorem area_le (a d : ℕ) (s : Shape) : area (a+1) s ≤ allowance (a+1) d s :=
  (Nat.mul_le_mul_left _ (show s.w+1 ≤ grow (a+1) s.level+s.w+1 by omega)).trans (Nat.le_add_right ..)

theorem power_le (a d : ℕ) (s : Shape) : (Header.scale (a+1) s+1)^d ≤ allowance (a+1) d s :=
  Nat.le_add_left ..

theorem laneSize (a W : ℕ) (s : Shape) (x : Data s) : size (laneFlat (a+1) W s x) ≤ 9*area (a+1) s := by
  rw [laneFlat, ← List.map_map,Padding.marks_size,List.length_map,List.length_range]
  have h := Nat.mul_le_mul_right (PhysicalWalshNode.inner (a+1) s) (max_le s.pref_pos (Nat.div_le_self s.pref W))
  change groups W s*PhysicalWalshNode.inner (a+1) s ≤ count (a+1) s at h
  calc
    _ ≤ count (a+1) s*(4*(s.w+1)+4)+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
    _ ≤ _ := by unfold area; ring_nf; omega

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep (charge_prefix)

/-- The polynomial ticket setup is shared across the row. Scanning the row
once for each selected bit contributes exactly the elementary prefix charge. -/
theorem walker_charge {a d e f C J N m S : ℕ} (s : Shape) (cut : Shape → ℕ)
    (hc : cut s ≤ ElementarySchedule.slotWidth (a+1) s)
    (ht : m ≤ J*(Header.scale (a+1) s+1)^f) (rows : N ≤ count (a+1) s)
    (work : S = C*(m+1)^e + (N+1)*(s.w+1)) (hd : f*e+1 ≤ d) :
    let K := C*(J+1)^e
    (cut s+1)*(S+1)+1 ≤ (K+3)*(allowance (a+1) d s+ElementarySweep.prefixExtra (a+1) cut s+1) ∧
    S+1 ≤ (K+2)*(allowance (a+1) d s+1) := by
  intro K
  let H := Header.scale (a+1) s+1
  have pos : 1 ≤ H^f := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have mBound : m+1 ≤ (J+1)*H^f := by rw [Nat.succ_mul]; change m ≤ J*H^f at ht; omega
  have poly := Nat.mul_le_mul_left C (Nat.pow_le_pow_left mBound e)
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at poly
  have vol := Nat.mul_le_mul_right (s.w+1) (Nat.succ_le_succ rows)
  have bound : S ≤ K*H^(f*e) + area (a+1) s := work.le.trans (Nat.add_le_add poly vol)
  have smaller := allowance_mono (A:=a+1) hd s
  have powfit : H^(f*e) ≤ allowance (a+1) d s :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (show f*e ≤ d by omega)).trans (power_le a d s)
  have fits := Nat.mul_le_mul_left K (powfit.trans (Nat.le_succ _))
  change K*H^(f*e) ≤ K*(allowance (a+1) d s+1) at fits
  have ar := area_le a d s
  constructor
  · calc
      _ ≤ (cut s+1)*(K*H^(f*e)+area (a+1) s+1)+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ bound)) _
      _ ≤ (K+3)*(allowance (a+1) (f*e+1) s+ElementarySweep.prefixExtra (a+1) cut s+1) :=
        charge_prefix a (f*e) K cut s hc
      _ ≤ _ := by gcongr
  · rw [Nat.add_mul]; omega

/-- Compile only the current header while the input row remains parked. -/
theorem prepare {a W d e : ℕ} (hd : 1 ≤ d) (de : d ≤ e) (cmd : Cmd)
    (tickets : Shape → List ElementarySchedule.Words)
    (compact : ∃ C : ℕ, ∀ s env p, Fits env cmd (pile 0 (send (Header.wire (a+1) s)) p)
      (pile 0 (send (tickets s)) p) (C*(Header.scale (a+1) s+1)^d)) :
    let A := fun t : XorInput W => allowance (a+1) e t.shape
    EffectiveBoundedTask.Runs (KernelEffectiveFamily.leftCmd cmd) A A
      (fun t => send (Header.wire (a+1) t.shape,laneFlat (a+1) W t.shape t.row))
      (fun t => send (tickets t.shape,laneFlat (a+1) W t.shape t.row)) := by
  intro A
  let p (t : XorInput W) := (Header.scale (a+1) t.shape+1)^d
  let query (t : XorInput W) := send (Header.wire (a+1) t.shape)
  let reply (t : XorInput W) := send (tickets t.shape)
  obtain ⟨C,hc⟩ := compact
  have first : EffectiveBoundedTask.Runs cmd p (fun t => (query t).count + p t) query reply := by
    apply EffectiveBoundedTask.Runs.of_time
    exact ⟨C,fun t env park => (hc t.shape env park).mono (Nat.mul_le_mul_left C (Nat.le_succ _))⟩
  have paired := AgendaOps.left first (fun t => send (laneFlat (a+1) W t.shape t.row))
  apply paired.bound 1 11
  all_goals intro t
  all_goals have px : p t ≤ A t := (power_le a d t.shape).trans (allowance_mono de t.shape)
  · omega
  · have h : Header.scale (a+1) t.shape+1 ≤ p t := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos (Header.scale (a+1) t.shape)) hd)
    have row := (laneSize a W t.shape t.row).trans (Nat.mul_le_mul_left 9 (area_le a e t.shape))
    change size (laneFlat (a+1) W t.shape t.row) ≤ 9*A t at row
    change Header.scale (a+1) t.shape + p t + size (laneFlat (a+1) W t.shape t.row) + 1 ≤ 11*(A t+1)
    omega

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileLowWalk
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical elementary walker for all arities and ticket streams -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileLowWalk
open IntegerMultiplication Code Strip Staff Carry Space PhysicalWalsh PhysicalWalshNode
open ElementaryGate (Bits2 natAction)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep (relabel)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep (gate_area)

/-- Creating unary cut rulers reads only one binary ticket. Its elapsed time
includes the output size, independently of the enclosing Walsh descriptor. -/
private theorem cuts : ∃ d C : ℕ,
    let b (t : Triple) := C*(size (compact t)+1)^d+size (ElementaryGate.header t.1 t.2.1 t.2.2)
    BoundedTask b b (send ∘ compact) (fun t => send (ElementaryGate.header t.1 t.2.1 t.2.2)) := by
  let r : Regime Triple := ⟨size ∘ compact,send ∘ compact,Dom.base _⟩
  have read : r.Has compact := r.self
  have p : Figure r (fun t => t.1) := ⟨_,read.ez Easy.fst,fun t => Header.binary_value _⟩
  have g : Figure r (fun t => t.2.1) := ⟨_,read.ez (Easy.snd.compose Easy.fst),fun t => Header.binary_value _⟩
  have b : Figure r (fun t => t.2.2) := ⟨_,read.ez (Easy.snd.compose Easy.snd),fun t => Header.binary_value _⟩
  have mint := ((Mint.tally p).pair (Mint.tally ((g.multiplied (Figure.natural 2)).multiplied b))).pair
    ((Mint.tally (p.multiplied g)).pair (Mint.tally b))
  exact mint.bounded

variable {σ : Bits2 → Bits2}

private theorem recordSize (t : World σ) (j : ℕ) : size (rows t j) ≤ 9*volume t := by
  rw [rows,← List.map_map,PhysicalWalsh.Padding.marks_size,List.length_map,List.length_range]
  unfold volume;ring_nf;omega

private theorem rulerSize {p g b : ℕ} (hp : 0<p) (hg : 0<g) (hb : 0<b) :
    size (ElementaryGate.header p g b) ≤ 8*(p*2*g*2*b)+7 := by
  have a : p ≤ p*2*g*2*b := by rw [show p*2*g*2*b = p*(2*g*2*b) by ring];exact Nat.le_mul_of_pos_right _ (by positivity)
  have h : g*2*b ≤ p*2*g*2*b := by rw [show p*2*g*2*b = (p*2)*(g*2*b) by ring]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have z : p*g ≤ p*2*g*2*b := by rw [show p*2*g*2*b = (p*g)*(2*2*b) by ring];exact Nat.le_mul_of_pos_right _ (by positivity)
  have r : b ≤ p*2*g*2*b := Nat.le_mul_of_pos_left _ (by positivity)
  unfold ElementaryGate.header
  simp only [size_prod,size_tally,tally_length];omega

/-- A single closed command (for the chosen two-bit lookup) processes every
stream. The outer parameter never selects an implementation by choice. -/
theorem universal (σ : Bits2 → Bits2) : ∃ d C : ℕ,
    let S (t : World σ) := C*(size (tickets t)+1)^d + volume t
    BoundedTask (fun t : World σ => (t.steps+1)*(S t+1)) S
      (fun t => send (tickets t,rows t 0)) (fun t => send (rows t t.steps)) := by
  obtain ⟨e,K,mint⟩ := cuts
  let d := e+1
  let C := K+1
  let S (t : World σ) := C*(size (tickets t)+1)^d+volume t
  let X := (t : World σ) × Fin (tickets t).length
  let j (z : X) : Fin z.1.steps := ⟨z.2,by simpa only [tickets,List.length_ofFn] using z.2.isLt⟩
  let P (z : X) := z.1.P (j z)
  let G (z : X) := z.1.G (j z)
  let B (z : X) := z.1.B (j z)
  let tag (z : X) : Triple := (P z,G z,B z)
  let v (z : X) := S z.1
  let top (z : X) := (tickets z.1).get z.2
  let head (z : X) := ElementaryGate.header (P z) (G z) (B z)
  let read (z : X) := Dusk.mark ∘ z.1.row z.2
  let input (z : X) := rows z.1 z.2
  let output (z : X) := rows z.1 (z.2.val+1)
  have hTicket (z : X) : top z = compact (tag z) := by simp only [top,tickets,List.get_eq_getElem,List.getElem_ofFn];rfl
  have hPart (z : X) : size (compact (tag z)) ≤ size (tickets z.1) := by
    have h := Sequence.size_drop (tickets z.1) z.2
    rw [List.drop_eq_getElem_cons z.2.isLt,size_cons] at h
    change size (top z) + _ + 1 ≤ size (tickets z.1) at h
    rw [← hTicket];omega
  have full (t : World σ) : t.count + 1 ≤ volume t := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have V (t : World σ) : volume t ≤ S t := Nat.le_add_left ..
  have Cap (t : World σ) : size (tickets t)+1 ≤ S t := by
    have h := Nat.pow_le_pow_right (Nat.succ_pos (size (tickets t))) (show 1 ≤ d by dsimp [d];omega)
    rw [pow_one] at h
    exact (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_right ..)
  have fit (z : X) : K*(size (compact (tag z))+1)^e ≤ v z := by
    apply le_trans _ (Nat.le_add_right ..)
    exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (Nat.succ_le_succ (hPart z)) e).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  have dims (z : X) : P z*2*G z*2*B z=z.1.count := z.1.dims _
  have cuts (z : X) : size (head z) ≤ 8*v z+7 := by
    have h := rulerSize (z.1.pPos (j z)) (z.1.gPos (j z)) (z.1.bPos (j z))
    change size (head z) ≤ 8*(P z*2*G z*2*B z)+7 at h
    rw [dims] at h
    have n := (full z.1).trans (V z.1); change z.1.count+1 ≤ v z at n;omega
  have start : BoundedTask v v (send ∘ top) (send ∘ head) := by
    have run := (mint.on tag).bound (time':=v) (space':=v) 10 10
      (fun z => by have h := fit z;have g := cuts z;change _ + size (head z)+1 ≤ 10*(v z+1);omega)
      (fun z => by have h := fit z;have g := cuts z;change _ + size (head z)+1 ≤ 10*(v z+1);omega)
    exact run.conform (fun _ => rfl) (fun _ => rfl) (fun z => congrArg send (hTicket z).symm) (fun _ => rfl)
  have inEq (z : X) : (List.range (P z*2*G z*2*B z)).map (read z) = input z := by rw [dims];rfl
  have outEq (z : X) : (List.range (P z*2*G z*2*B z)).map (read z ∘ natAction (G z) (B z) σ) = output z := by
    rw [dims];apply List.map_congr_left;intro n _;exact congrArg Dusk.mark (z.1.next (j z) n).symm
  have budget (z : X) : ElementaryGate.budget (P z) (G z) (B z)
      (size ((List.range (P z*2*G z*2*B z)).map (read z)))+1 ≤ 12*(v z+1) := by
    rw [inEq]
    have h := (recordSize z.1 z.2).trans (Nat.mul_le_mul_left 9 (V z.1))
    have g := gate_area (z.1.pPos (j z)) (z.1.gPos (j z)) (z.1.bPos (j z))
    change (P z+1)*(G z+1)*(B z+1) ≤ 2*(P z*2*G z*2*B z) at g
    rw [dims] at g
    have u := (full z.1).trans (V z.1)
    change size (input z) ≤ 9*v z at h;change z.1.count+1 ≤ v z at u
    unfold ElementaryGate.budget;omega
  have gate := (ElementaryGate.boundedOrdinal σ P G B read).bound 12 12 budget budget
  have op : BoundedTask v v (fun z=>send (head z,input z)) (fun z=>send (head z,output z)) :=
    gate.conform (fun _ => rfl) (fun _ => rfl) (fun z=>congrArg (fun q => send (head z,q)) (inEq z))
      (fun z=>congrArg (fun q => send (head z,q)) (outEq z))
  have step := relabel v top head input output start op
  have walk := Sequence.walk tickets rows (fun t _ => S t) (fun t => 9*S t)
    (fun t k _ => (recordSize t k).trans (Nat.mul_le_mul_left 9 (V t)))
    (step.mono (fun _ => le_rfl) (fun z => Nat.le_mul_of_pos_left (v z) (by decide : 0 < 9)))
  refine ⟨d,C,?_⟩
  apply (walk.bound (time':=fun t=> (t.steps+1)*(S t+1)) (space':=S) 15 11 ?_ ?_).conform
    (fun _ => rfl) (fun _ => rfl) (fun _=>rfl) (fun t => congrArg (fun k => send (rows t k)) (List.length_ofFn (f:=fun j : Fin t.steps => (Header.binary (t.P j),Header.binary (t.G j),Header.binary (t.B j)))))
  · intro t
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have len : (tickets t).length = t.steps := List.length_ofFn
    rw [len]
    change size (tickets t)+9*S t+1+t.steps*(S t+(size (tickets t)+9*S t)+1)+1 ≤ 15*((t.steps+1)*(S t+1)+1)
    have a := Cap t
    have b := Nat.mul_le_mul_left t.steps a
    ring_nf at b ⊢;omega
  · intro t;have := Cap t;omega

end PhysicalWalshCompileLowWalk

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical prefix-XOR commands for varying Walsh templates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax Filter
open PhysicalWalshCompileSwapRulers (Control World regime)
open PhysicalWalshCompileElementaryAgenda (steps agenda)
open ElementaryGate (Bits2)

private theorem fixedWalk (b : Bool) : ∃ d C cmd, Walks b d C cmd := by
  obtain ⟨d,C,c,h⟩ := PhysicalWalshCompileLowWalk.universal (direction b)
  exact ⟨d,C,c,h⟩

/-- A run on the normalized local clock, for the actual slot and orientation. -/
private theorem release {a W D d e f E C J : ℕ} (stepsOf : World → ℕ)
    (bound : ∀ u, stepsOf u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape) (i j : Fin (a+1)) (ne : i ≠ j)
    (header walk : Cmd) (hd : 1 ≤ d) (de : d ≤ E) (fe : f*e+1 ≤ E)
    (hc : ∃ B : ℕ, ∀ s env park,
      Fits env header (pile 0 (send (Header.wire (a+1) s)) park)
        (pile 0 (send (agenda stepsOf (world W i j D s))) park) (B*(Header.scale (a+1) s+1)^d))
    (hs : ∀ s, size (agenda stepsOf (world W i j D s)) ≤ J*(Header.scale (a+1) s+1)^f)
    (hw : Walks (decide (i.val<j.val)) e C walk) :
    let c s := stepsOf (world W i j D s)
    PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W) (nodeScan a W E (ElementarySweep.prefixExtra (a+1) c))
      (nodeArena a W E) (PhysicalWalshCompileXorSwap.slice c i j) ((KernelEffectiveFamily.leftCmd header).join walk) := by
  intro c
  let tWorld := instanceOf (W:=W) stepsOf bound i j ne D
  let T (t : XorInput W) := nodeScan a W E (ElementarySweep.prefixExtra (a+1) c) t.shape
  let S (t : XorInput W) := nodeArena a W E t.shape
  let N (t : XorInput W) := groups W t.shape*PhysicalWalshNode.inner (a+1) t.shape
  let V (t : XorInput W) := C*(size (agenda stepsOf (world W i j D t.shape))+1)^e+(N t+1)*(t.shape.w+1)
  have dominates (s : Shape) : allowance (a+1) E s ≤ nodeArena a W E s := le_max_left ..
  have prelude_ := prepare (W:=W) hd de header (fun s => agenda stepsOf (world W i j D s)) hc
  have pre := prelude_.mono (t':=T) (s':=S) (fun t => (dominates t.shape).trans (Nat.le_add_right ..))
    (fun t => dominates t.shape)
  have walkRun := EffectiveBoundedTask.Runs.on hw tWorld
  let K := C*(J+1)^e
  have charges (t : XorInput W) : (c t.shape+1)*(V t+1)+1 ≤ (K+3)*(T t+1) ∧ V t+1 ≤ (K+2)*(S t+1) := by
    have rows : N t ≤ count (a+1) t.shape := Nat.mul_le_mul_right _
      (max_le t.shape.pref_pos (Nat.div_le_self ..))
    have ⟨rt,rs⟩ := walker_charge (d:=E) (e:=e) (C:=C) (N:=N t) (S:=V t) t.shape c
      (bound (world W i j D t.shape)) (hs _) rows rfl fe
    exact ⟨rt.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add_right (dominates t.shape) _))),
      rs.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (dominates t.shape)))⟩
  have post := walkRun.bound (t':=T) (s':=S) (K+3) (K+2) (fun t => (charges t).1) (fun t => (charges t).2)
  have stages : EffectiveBoundedTask.Runs walk T S
      (fun t => send (agenda stepsOf (world W i j D t.shape), laneFlat (a+1) W t.shape t.row))
      (fun t => send (laneFlat (a+1) W t.shape (PhysicalWalshCompileXorSwap.slice c i j t.shape t.row))) := by
    apply AgendaOps.conform post (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl)
    intro t
    change send (agenda stepsOf (world W i j D t.shape),
      laneFlat (a+1) W t.shape (t.row ∘ ElementarySweep.address i j t.shape 0)) = _
    rw [show t.row ∘ ElementarySweep.address i j t.shape 0 = t.row from funext fun n => congrArg t.row (ElementarySweep.address_zero i j t.shape n)]
  exact pre.sequence stages

private theorem effective_emitter (header : Control → Cmd) (w : Bool → Cmd) (h : Effective ltr header) :
    Effective ltr (emitter header w) := by
  apply (KernelEffectiveFamily.effective_left h).join
  have pred : PrimrecPred (fun k : Control => k.2.2.1 < k.2.2.2.1) :=
    Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (Computable.cond pred.decide.to_comp (Computable.const (file ltr (w true))) (Computable.const (file ltr (w false)))).of_eq
    (fun k => by by_cases lt : k.2.2.1 < k.2.2.2.1 <;> simp [lt])

/-- The raw compiler emits one header generator followed by one of two fixed
ticket walkers. One polynomial degree and register bound suffice for every
slot, reserve degree, recursive width, and row. -/
theorem compiledFor (stepsOf : World → ℕ) (known : IntegerMultiplication.Staff.Realizes regime stepsOf)
    (bound : ∀ u, stepsOf u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape) : ∃ (R E : ℕ) (c : Control → Cmd),
    Effective ltr c ∧ (∀ k, Within R (c k)) ∧
    ∀ a W (i j : Fin (a+1)), i ≠ j → ∀ D d, E ≤ d →
      PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W) (nodeScan a W d (ElementarySweep.prefixExtra (a+1) (fun s => stepsOf (world W i j D s))))
        (nodeArena a W d) (PhysicalWalshCompileXorSwap.slice (fun s => stepsOf (world W i j D s)) i j) (c (a+1,W,i.val,j.val,D)) := by
  have generated := PhysicalWalshCompileElementaryAgenda.generated stepsOf known
  obtain ⟨N,d,header,hd,he,hr,hc⟩ := PhysicalWalshCompileSwapRulers.configured generated
  obtain ⟨f,hs⟩ := PhysicalWalshCompileSwapRulers.compact_size generated
  choose exp coef walk hw using fixedWalk
  let E := max d (f*(max (exp false) (exp true))+1)
  obtain ⟨R,rR,hN,hF,hT⟩ := ((eventually_gt_atTop (0:ℕ)).and ((eventually_ge_atTop N).and
    ((RegisterSelect.within_eventually (walk false)).and (RegisterSelect.within_eventually (walk true))))).exists
  refine ⟨R,E,emitter header walk,effective_emitter header walk he,fun k => ?_,?_⟩
  · refine ⟨KernelEffectiveFamily.within_left rR (RegisterSelect.within_mono hN _ (hr k)),?_⟩
    split <;> assumption
  intro a W i j ne D n hn
  obtain ⟨B,hB⟩ := hc a W i j D
  obtain ⟨J,hJ⟩ := hs a W i j D
  let b := decide (i.val<j.val)
  have eqn : (if i.val < j.val then walk true else walk false) = walk b := by by_cases lt : i.val < j.val <;> simp [b,lt]
  have e : exp b ≤ max (exp false) (exp true) := by cases b <;> first | exact le_max_left .. | exact le_max_right ..
  have h₁ : d ≤ n := (le_max_left ..).trans hn
  have h₂ : f*exp b+1 ≤ n := (Nat.succ_le_succ (Nat.mul_le_mul_left f e)).trans ((le_max_right ..).trans hn)
  unfold emitter
  simp only [eqn]
  apply release stepsOf bound i j ne _ _ hd h₁ h₂ _ hJ (hw b)
  refine ⟨B,fun s env park => ?_⟩
  simpa only [Nat.add_zero,world,PhysicalWalshCompileSwapRulers.control,PhysicalWalshCompileSwapRulers.descriptor] using hB s env park

/-- Full-width and fixed-reserve specializations of the generated sweep. -/
theorem compiled (trim : Bool) : ∃ (R E : ℕ) (c : Control → Cmd),
    Effective ltr c ∧ (∀ k, Within R (c k)) ∧
    ∀ a W (i j : Fin (a+1)), i ≠ j → ∀ D d, E ≤ d →
      PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W) (nodeScan a W d (ElementarySweep.prefixExtra (a+1) (cut trim D (a+1))))
        (nodeArena a W d) (PhysicalWalshCompileXorSwap.slice (cut trim D (a+1)) i j) (c (a+1,W,i.val,j.val,D)) :=
  compiledFor (steps trim) (PhysicalWalshCompileElementaryAgenda.steps_realizes trim)
    (PhysicalWalshCompileElementaryAgenda.steps_le trim)

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryFull
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A complete effective elementary router on the raw XOR operands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax KernelPass.ComputableSyntax

theorem full_slice {a : ℕ} (src dst : Fin (a+1)) (ne : src ≠ dst) :
    PhysicalWalshCompileXorSwap.slice (cut false 0 (a+1)) src dst = PhysicalWalshNode.xor a (dst,src) := by
  funext s x n
  exact congrArg x (ElementarySweep.address_full src dst ne s n)

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileScan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named linear scans on bounded intermediate packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space PhysicalWalsh

variable {I : Type} {V : I → ℕ} {p q r : I → Tree} {c d : Cmd}

theorem Small.fork (hp : Small V p) (hq : Small V q) : Small V (fun i => .fork (p i) (q i)) := by
  obtain ⟨C,hc⟩ := hp
  obtain ⟨D,hd⟩ := hq
  refine ⟨C+D+1,fun i => ?_⟩
  have := hc i; have := hd i
  simp only [Tree.count,Nat.add_mul,Nat.one_mul]; omega

namespace Scan

theorem output (h : Scan c V p q) : Small V q := by
  obtain ⟨C,hc⟩ := h.input
  obtain ⟨D,hd⟩ := (show Task V p q from ⟨c,h.time⟩).sizeBound
  exact ⟨C+D,fun i => by rw [Nat.add_mul]; exact (hd i).trans (Nat.add_le_add_right (hc i) _)⟩

theorem seq (h : Scan c V p q) (g : Scan d V q r) : Scan (c.join d) V p r := by
  obtain ⟨C,hc⟩ := h.time
  obtain ⟨D,hd⟩ := g.time
  refine ⟨h.input,C+D+2,fun i env s => ((hc i env s).join (hd i env s)).mono ?_⟩
  simp only [Nat.add_mul]; omega

theorem park (h : Scan c V p q) (z : I → Tree) (hz : Small V z) :
    Scan (left c) V (fun i => .fork (p i) (z i)) (fun i => .fork (q i) (z i)) := by
  obtain ⟨C,hc⟩ := h.time
  refine ⟨h.input.fork hz,C+7,fun i env s => ?_⟩
  apply (fits_pair ((hc i env (pile 0 (z i) s)).join (fits_pack (q i) (z i) s 0 env))).mono
  rw [Nat.add_mul]; omega

theorem linear {A B : Type} [Codec A] [Codec B] {f : A → B} (h : KernelEffectiveFamily.Runs c f)
    (a : I → A) (small : Small V (send ∘ a)) : Scan c V (send ∘ a) (fun i => send (f (a i))) := by
  obtain ⟨D,hd⟩ := h
  obtain ⟨C,hc⟩ := small
  refine ⟨⟨C,hc⟩,D*(C+1),fun i env s => (hd (a i) env s).mono ?_⟩
  have cap := hc i
  change size (a i) ≤ C*(V i+1) at cap
  rw [Nat.mul_assoc,Nat.succ_mul]
  exact Nat.mul_le_mul_left D (by omega)

theorem closed (h : Scan c V p q) : ClosedRuns c V V p q := by
  obtain ⟨C,hc⟩ := h.input
  obtain ⟨D,hd⟩ := h.time
  refine ⟨C+D,fun i env park b hpark => ?_⟩
  have cap := (hpark.pile 0 (p i)).mono (Nat.add_le_add_left (hc i) b)
  have clock : D*(V i+1) ≤ (C+D)*(V i+1) := by rw [Nat.add_mul]; omega
  apply (BoundedFits.of_fits (hd i env park) (cap := b+(C+D)*(V i+1)) (depth := (C+D)*(V i+1)) ?_ clock).mono clock le_rfl le_rfl
  intro j
  have hj := cap j
  rw [Nat.add_mul]; omega

end Scan
end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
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

theorem strip_bitstring {m : ℕ} (bits : List Bool) (h : bits.length=m) :
    strip (Series.natural m) (bitstringBeads bits h) = send bits := by
  let bs (i : Fin m) := bits[i.val]'(h ▸ i.isLt)
  have repr (i : Fin m) : send (bitstringBeads bits h i) = send (bs i) := by
    change Tree.atom (notify (notify.symm _)) = Tree.atom _
    rw [Equiv.apply_symm_apply]
  unfold strip
  simp_rw [repr]
  rw [stripe_eq']
  congr 1
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  simp [Series.natural,Series.fixed,Series.tab,bs]

variable {I : Type} (w : I → ℕ) (x : (i : I) → List (Dusk.Grain (w i)))

variable (b : I → ℕ) (gs : (i : I) → List (List (Dusk.Grain (w i))))
    (uniform : ∀ i g, g ∈ gs i → g.length = b i)

include uniform

omit uniform

@[simp] theorem strip_payload {w : ℕ} (b : ℕ) (x : ℕ → Dusk.Grain w) (n : ℕ) :
    strip (Series.natural (b*(2*(w+1)))) (payloadBeads b x n) = send (payload b x n) :=
  strip_bitstring _ _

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
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorOpcode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing native address instructions between two spectator fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Staff IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space NearSquareRoot.Controlled
open NearSquareRoot.Controlled.PositionProgram XorReserve

theorem cell_size {P k : ℕ} {U : Type} (u : Series U)
    (f : (Fin k → Bool) → Block 2 P → U → Bead) (a) : (cell u f a).count ≤ 2*u.count+1 :=
  bulk _ _

theorem store_size {P k B m : ℕ} {U : Type} (u : Series U)
    (f : (Fin k → Bool) → Block 2 P → U → Bead) (h : u.count ≤ pack B m) (hm : 0 < m) :
    (store u f).count ≤ 5*volume P k B m := by
  have h₁ := stripe_size (line 2 (P+k)) (cell u f) _ (cell_size u f)
  rw [lineSize] at h₁
  have h₂ : 0 < pack B m := Nat.mul_pos (Nat.two_pow_pos _) hm
  have h₃ := Nat.mul_le_mul_left (2^(P+k)) (show 2*u.count+1+1 ≤ 4*pack B m by omega)
  have h₄ : 0 < 2^(P+k)*pack B m := Nat.mul_pos (Nat.two_pow_pos _) h₂
  change (store u f).count ≤ _ at h₁
  rw [show volume P k B m = 2^(P+k)*pack B m by simp only [XorReserve.volume,XorReserve.pack,pow_add,mul_assoc]]
  rw [Nat.mul_left_comm] at h₃
  omega

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorWindow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric address of the emitted aligned XOR window

The low third of the native window is a scratch chunk. The high third is the
source and the middle third is the destination. The enclosing stream may have
arbitrary positive spectator strides and any number of leading rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorSweep

open Controlled Controlled.PositionProgram Controlled.PositionPreparation PhysicalWalshNode

/-- The actual emitted gate reads one aligned window in little-endian order.
When `k` is not a multiple of three, its remaining high bits stay fixed. -/
theorem directed_bits (k n : ℕ) :
    directed (gate (k/3)) (fun i : Fin k => n.testBit i.val) =
      fun i => (XorBits.window (2*(k/3)) (k/3) (k/3) n).testBit i.val := by
  funext i
  obtain ⟨v,rfl⟩ := (threeChunksWithTail k).symm.surjective i
  rcases v with ⟨c,j⟩|j
  · have hj := j.isLt
    fin_cases c
    · simp [gate,directed,threeChunksWithTail_bulk,XorBits.window_bit,show ¬ k/3 ≤ j.val by omega]
    · have h1 : k/3 ≤ j.val+k/3 ∧ j.val+k/3 < k/3+k/3 := by omega
      simp [gate,directed,chunkWord,xorFrom,threeChunksWithTail_bulk,XorBits.window_bit,h1,Nat.mul_comm 2]
    · have h : ¬ (j.val+(k/3)*2 < k/3+k/3) := by omega
      simp [gate,directed,threeChunksWithTail_bulk,XorBits.window_bit,h]
  · have h : ¬ (3*(k/3)+j.val < k/3+k/3) := by omega
    simp [directed,threeChunksWithTail_tail,XorBits.window_bit,h]

theorem directedIndex_window (k : ℕ) (i : Fin (2^k)) : (directedIndex k i).val =
    XorBits.window (2*(k/3)) (k/3) (k/3) i.val := by
  have mask := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (i.val/2^(2*(k/3))) (Nat.two_pow_pos (k/3))) (Nat.two_pow_pos (k/3))
  rw [←pow_add] at mask
  have fit : XorBits.window (2*(k/3)) (k/3) (k/3) i.val < 2^k := Nat.xor_lt_two_pow i.isLt
    (mask.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  apply congrArg Fin.val (a₂ := (⟨_,fit⟩ : Fin (2^k)))
  apply (BoxFin.addressDigits k).injective
  rw [directedIndex,Equiv.apply_symm_apply]
  exact directed_bits k i.val

theorem directedRead_window (L suffix n : ℕ) :
    directedRead L suffix n = XorBits.window (2*L) L L (n/suffix)*suffix+n%suffix := by
  unfold directedRead
  rw [directedIndex_window,show (3*L)/3 = L by omega,XorBits.window_mod (by omega) (by omega)]

/-- In the packed array, pulling back a native row holds its high ordinal
and its low spectator fixed. The spectator stride can be nonbinary. -/
theorem directedRead_at (L S pref : ℕ) (i : Fin (2^(3*L))) (low : Fin S) :
    directedRead L S ((pref*2^(3*L)+i.val)*S+low.val) =
      (pref*2^(3*L)+(directedIndex (3*L) i).val)*S+low.val := by
  have quotient (A : ℕ) (z : Fin A) (x : ℕ) : (x*A+z.val)/A = x := by
    rw [Nat.mul_comm x,Nat.mul_add_div z.pos,Nat.div_eq_of_lt z.isLt,Nat.add_zero]
  have residue (A : ℕ) (z : Fin A) (x : ℕ) : (x*A+z.val)%A = z.val := by
    rw [Nat.mul_comm x,Nat.mul_add_mod,Nat.mod_eq_of_lt z.isLt]
  simp only [directedRead,quotient,residue]

theorem wordAddress_directed (L S pref : ℕ) (low : Fin S) (w : Fin (3*L) → Bool) :
    wordAddress L S pref low (directed (gate L) w) =
      directedRead L S (wordAddress L S pref low w) := by
  unfold wordAddress
  rw [directedRead_at]
  simp [directedIndex]

open IntegerMultiplication.Adic IntegerMultiplication.Packed

/-- The actual P192 binary row in the flat stream has precisely the ordinal
used for the native Boolean input to the emitted opcode interpreter. -/
theorem wordAddress_prefix {P L S : ℕ} (pref : Block 2 P) (b : Block 2 (3*L)) (low : Fin S) :
    wordAddress L S (number pref) low (prefixBit b) =
      number ((prefixView rfl).cast (pref,b))*S+low.val := by
  have bits : (BoxFin.addressDigits (3*L)).symm (prefixBit b) = flatAddress 2 (3*L) b := by
    apply (BoxFin.addressDigits (3*L)).injective
    rw [Equiv.apply_symm_apply]
    funext i
    change prefixBit b i = (flatAddress 2 (3*L) b).val.testBit i.val
    rw [prefixBit_number,flatAddress_val]
  unfold wordAddress
  rw [bits,flatAddress_val]
  change _ = number ((tile 2 P (3*L)).cast (pref,b))*S+low.val
  rw [tile_n,Nat.mul_comm (number pref)]

/-- Move an integer window above a preserved low bit field. -/
theorem window_shift (h src dst L u : ℕ) :
    XorBits.window (h+src) (h+dst) L u =
      XorBits.window src dst L (u/2^h)*2^h + u%2^h := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm (XorBits.window ..), Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    XorBits.window_bit]
  by_cases low : i < h
  · have outside : ¬(h+dst ≤ i ∧ i < h+dst+L) := by omega
    simp [low,outside,Nat.testBit_mod_two_pow]
  · have inside : (h+dst ≤ i ∧ i < h+dst+L) ↔ (dst ≤ i-h ∧ i-h < dst+L) := by omega
    rw [ite_eq_right low,XorBits.window_bit,if_congr inside rfl rfl]
    simp only [Nat.testBit_div_two_pow]
    congr 1
    · congr 1 <;> congr 1 <;> omega
    · congr 1; omega

/-- A native three-field gate acts on an interior window above an arbitrary
low spectator stride and below an arbitrary high prefix. -/
theorem directedRead_shift (L h suffix n : ℕ) :
    directedRead L (suffix*2^h) n =
      XorBits.window (h+2*L) (h+L) L (n/suffix)*suffix+n%suffix := by
  rw [directedRead_window,window_shift,Nat.div_div_eq_div_mul,Nat.mod_mul]
  ring

theorem xorIndex_directed_shift {a : ℕ} (g : Fin (a+1) × Fin (a+1)) (ne : g.1 ≠ g.2)
    (s : Shape) (h : ℕ)
    (src : XorBits.offset (grow (a+1) (s.level-1)) g.2 = h+2*grow (a+1) (s.level-1))
    (dst : XorBits.offset (grow (a+1) (s.level-1)) g.1 = h+grow (a+1) (s.level-1)) (n : ℕ) :
    xorIndex a g s n = directedRead (grow (a+1) (s.level-1)) (s.suff*2^h) n := by
  rw [XorBits.xorIndex_eq g ne,directedRead_shift,src,dst]

/-- MSF slot 1 feeds slot 2, with slot 3 as the low scratch field. Slot 0
is available as an unchanged high prefix; all later slots join the stride. -/
theorem xorIndex_interior {a : ℕ} (wide : 3 ≤ a) (s : Shape) (n : ℕ) :
    let L := grow (a+1) (s.level-1)
    xorIndex a (⟨2,by omega⟩,⟨1,by omega⟩) s n = directedRead L (s.suff*2^((a-3)*L)) n := by
  intro L
  apply xorIndex_directed_shift _ (by intro e; exact (by decide : (2:ℕ) ≠ 1) (congrArg Fin.val e)) s ((a-3)*L) _ _ n
  · change (a-1)*L = (a-3)*L+2*L
    rw [←Nat.add_mul,show a-3+2 = a-1 by omega]
  · change (a-2)*L = (a-3)*L+L
    rw [←Nat.succ_mul,show (a-3).succ = a-2 by omega]

end PhysicalWalsh.XorSweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorDusk
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An aligned XOR on the original flat tape of fixed-point records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Staff IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space NearSquareRoot.Controlled
open NearSquareRoot.Controlled.PositionProgram XorReserve XorSweep PhysicalWalshSwapCodec

private theorem ordered {A : Type} [Codec A] {K : ℕ} (f : Block 2 K → Tree) (y : ℕ → A)
    (eqn : ∀ a, f a = send (y (number a))) :
    stripe (line 2 K) f = send ((List.range (2^K)).map y) := by
  let record (i:Fin (2^K)) := y i.val
  have same : f = fun a => send ((record ∘ flatAddress 2 K) a) := by
    funext a; simpa only [record,Function.comp_apply,flatAddress_val] using eqn a
  rw [same,stripe_eq',line_tab_addresses]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range,record]

theorem store_row {P L S w : ℕ} (x : ℕ → Dusk.Grain w) :
    store (Series.natural (S*(2*(w+1)))) (duskRow (P:=P) (L:=L) x) =
      send ((List.range (2^(P+3*L))).map (payload S x)) := by
  apply ordered
  intro a
  obtain ⟨⟨pref,b⟩,rfl⟩ := (prefixView (rfl : P+3*L=P+3*L)).cast.surjective a
  rw [cell_at,duskRow,strip_payload,wordAddress_prefix]
  simp

private theorem read_payload {L S w : ℕ} (hs : 0 < S) (x : ℕ → Dusk.Grain w) (n : ℕ) :
    payload S (x ∘ directedRead L S) n = payload S x (directedRead L 1 n) := by
  have eqn : x ∘ directedRead L S = fun j => x (directedRead L 1 (j/S)*S+j%S) := by
    funext j; simp [directedRead_window,Nat.mod_one]
  rw [eqn,payload_map hs]

theorem store_result {P L S w : ℕ} (hs : 0 < S) (x : ℕ → Dusk.Grain w) :
    store (Series.natural (S*(2*(w+1)))) (duskRow (P:=P) (L:=L) x ∘ directed (gate L)) =
      send ((List.range (2^(P+3*L))).map (payload S (x ∘ directedRead L S))) := by
  apply ordered
  intro a
  obtain ⟨⟨pref,b⟩,rfl⟩ := (prefixView (rfl : P+3*L=P+3*L)).cast.surjective a
  rw [cell_at]; simp only [Function.comp_apply,duskRow,strip_payload,wordAddress_directed,wordAddress_prefix,mul_one,
    Fin.val_zero,Nat.add_zero,read_payload hs]

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorInteriorHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical rulers of the interior Walsh XOR

A three-slot XOR keeps one leading slot inside the packed prefix and carries
all the slots after the moving window inside its payload. Its two packing
rulers are built from the original compact Walsh descriptor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Interior

open IntegerMultiplication Code Strip Carry Staff PhysicalWalsh Space

/-- The three moving chunks, the fixed leading chunk, and the suffix of
remaining chunks occupy the entire positive-level Walsh grid. -/
theorem rows_mul_S {a W : ℕ} {s : Shape} (ha : 4 ≤ a) (hlevel : 0 < s.level) :
    rows a W s * S a s = SwapPrefix.paddedSize (a+1) W s := by
  have split : L (a+1) s + 3*L (a+1) s + B a s = grow (a+1) s.level := by
    have eq : a+1 = (a-3)+4 := by omega
    calc
      _ = (a+1)*L (a+1) s := by
        unfold B
        rw [show (a+1)*L (a+1) s = ((a-3)+4)*L (a+1) s from congrArg (·*L (a+1) s) eq]
        ring
      _ = grow (a+1) s.level := by
        unfold L grow
        rw [show s.level = s.level-1+1 by omega] at ⊢
        simp only [Nat.add_sub_cancel,pow_succ] <;> ring
  unfold rows S P SwapPrefix.paddedSize inner
  rw [← split]
  simp only [pow_add]
  ring

private theorem hdr_bound {a W d : ℕ} {s : Shape} (ha : 4 ≤ a) (hl : 0 < s.level) :
    size (header a W s) ≤ 25*(allowance (a+1) (d+1) s+1) := by
  let q := allowance (a+1) (d+1) s
  let n := rows a W s * S a s
  have hc : n ≤ 2*count (a+1) s := (rows_mul_S ha hl).le.trans
    ((SwapPrefix.paddedSize_le (a+1) W s).trans (Nat.mul_le_mul_left _ (SwapPrefix.length_le_count ..)))
  have cap : (count (a+1) s+1)*(s.w+1) ≤ q :=
    (Nat.mul_le_mul_left _ (show s.w+1 ≤ grow (a+1) s.level+s.w+1 by omega)).trans (Nat.le_add_right ..)
  have nv : n*(s.w+1) ≤ 2*q := calc
    _ ≤ (2*count (a+1) s)*(s.w+1) := Nat.mul_le_mul_right _ hc
    _ ≤ 2*((count (a+1) s+1)*(s.w+1)) := by rw [Nat.mul_assoc]; gcongr; omega
    _ ≤ _ := Nat.mul_le_mul_left _ cap
  have rowpos : 0 < rows a W s := Nat.two_pow_pos _
  have spos : 0 < S a s := Nat.mul_pos s.suff_pos (Nat.two_pow_pos _)
  have rsmall : rows a W s ≤ n := Nat.le_mul_of_pos_right _ spos
  have ssmall : S a s ≤ n := Nat.le_mul_of_pos_left _ rowpos
  have sm := Nat.mul_le_mul_right (s.w+1) ssmall
  have nsmall : n ≤ n*(s.w+1) := Nat.le_mul_of_pos_right _ (by omega)
  have sw : s.w+1 ≤ n*(s.w+1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos rowpos spos)
  have compact : size (Header.wire (a+1) s) ≤ q := by
    have hp := Nat.pow_le_pow_right (n:=Header.scale (a+1) s+1) (by omega) (show 1 ≤ d+1 by omega)
    rw [pow_one] at hp
    exact (Nat.le_add_right _ 1).trans (hp.trans (Nat.le_add_left ..))
  change size (header a W s) ≤ 25*(q+1)
  simp only [header,size_prod,size_tally,tally_length]
  simp only [size_prod,size_tally] at compact
  rw [show rows a W s * S a s = n from rfl]
  rw [Nat.mul_left_comm (S a s) 2]; omega

end PhysicalWalshNode.Interior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform descriptor for a physical three-slot XOR

The native program receives just its two address widths. Both tallies fit
inside the original compact Walsh descriptor at every active interior node.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInteriorHeader

open IntegerMultiplication Code Space Strip Staff Carry PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers CommonRegisters GeneratorSyntax

theorem native_scale_le (t : World) (ha : 4 ≤ t.a) (hl : 0 < t.shape.level) :
    nativeRegime.scale t ≤ Header.scale (t.a+1) t.shape := by
  have g : groups t.W t.shape ≤ t.shape.pref+1 := (max_le t.shape.pref_pos (Nat.div_le_self ..)).trans (Nat.le_succ _)
  have hg := Nat.clog_mono_right 2 g
  have level : (t.a+1)*Interior.L (t.a+1) t.shape = grow (t.a+1) t.shape.level := by
    unfold Interior.L grow
    rw [Nat.mul_left_comm,← pow_succ',Nat.sub_add_cancel hl]
  have two := Nat.mul_le_mul_right (Interior.L (t.a+1) t.shape) (by omega : 2 ≤ t.a+1)
  rw [level] at two
  change size (tally (Nat.clog 2 (groups t.W t.shape)+Interior.L (t.a+1) t.shape),tally (Interior.L (t.a+1) t.shape)) ≤ _
  rw [Header.scale_exact]
  simp only [size_prod,size_tally,tally_length]
  omega

private theorem rowWidth : Figure regime (fun t : World => Interior.S t.a t.shape) := by
  have b : Realizes regime (fun t : World => t.a-3) := by
    convert arity.minused (Realizes.fix 4) using 1
    all_goals try with_reducible_and_instances rfl
    funext t; omega
  exact suff.multiplied ((Figure.natural 2).repeated (b.times slot))

/-- The body reads every layout parameter from its input. The large record
and payload rulers cost their emitted length. -/
theorem mint : Mint regime keys := by
  have p : Realizes regime (fun t : World => Interior.P (t.a+1) t.W t.shape) := group.short_log.plus slot
  have h : regime.Has native := p.pair slot
  have n : Figure regime (fun t : World => Interior.rows t.a t.W t.shape) :=
    (Figure.natural 2).repeated (p.plus ((Realizes.fix 3).times slot))
  have bits := (Realizes.fix 2).times width
  exact ((Mint.tally n).pair (Mint.tally (rowWidth.multiplied (Figure.of_spoken bits)))).pair
    ((Mint.of_has h).pair ((Mint.tally (n.multiplied rowWidth)).pair (Mint.of_has bits)))

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Interior (hdr_bound)

theorem keys_size (t : World) (d : ℕ) (ha : 4 ≤ t.a) (hl : 0 < t.shape.level) :
    size (keys t) ≤ 25*(allowance (t.a+1) (d+1) t.shape+1) := by
  have small := native_scale_le t ha hl
  change size (native t) ≤ size (Header.wire (t.a+1) t.shape) at small
  have b := hdr_bound (W:=t.W) (d:=d) ha hl
  simp only [Interior.header,size_prod] at b
  simp only [keys,size_prod]
  change size (tally (Interior.P (t.a+1) t.W t.shape),tally (Interior.L (t.a+1) t.shape)) ≤ _ at small
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right small _) _) _) _) b

/-- Every literal specialization emits the native packing and unpacking
keys from the ordinary Walsh wire using a common register bound and degree. -/
theorem compiled : ∃ (R d : ℕ) (c : Control → Cmd), 1 ≤ d ∧ Effective ltr c ∧
    (∀ k, Within R (c k)) ∧ ∀ a W (i j : Fin (a+1)) D, 4 ≤ a → ∃ C : ℕ,
      ∀ (s : Shape), 0 < s.level → let t : World := ⟨a,W,i,j,D,s⟩
        (∀ env park, Fits env (c (control t)) (pile 0 (send (descriptor t)) park)
          (pile 0 (send (keys t)) park) (C*(allowance (a+1) d s+1))) ∧
        size (keys t) ≤ C*(allowance (a+1) d s+1) := by
  obtain ⟨R,d,c,hd,eff,reg,h⟩ := configuredMint mint
  refine ⟨R,d+1,c,by omega,eff,reg,?_⟩
  intro a W i j D ha
  obtain ⟨C,run⟩ := h a W i j D
  refine ⟨C*26+25,fun s hl => ?_⟩
  let t : World := ⟨a,W,i,j,D,s⟩
  let v := allowance (a+1) (d+1) s+1
  have hsize : size (keys t) ≤ 25*v := keys_size t d ha hl
  have power : (Header.scale (a+1) s+1)^d ≤ v :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)).trans ((Nat.le_add_left ..).trans (Nat.le_succ _))
  have bound := Nat.mul_le_mul_left C (show (Header.scale (a+1) s+1)^d+size (keys t) ≤ 26*v by omega)
  rw [← Nat.mul_assoc] at bound
  constructor
  · intro env park
    apply (run s env park).mono
    change C*((Header.scale (a+1) s+1)^d+size (keys t)) ≤ (C*26+25)*v
    rw [Nat.add_mul]; omega
  · change size (keys t) ≤ (C*26+25)*v
    rw [Nat.add_mul]; omega

end PhysicalWalshCompileInteriorHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorHeaderRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emit the interior gate's header while its record stream is parked -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInteriorHeader

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers CommonRegisters GeneratorSyntax PhysicalWalshCompile
open KernelPass.ComputableSyntax

theorem primrec_rawKey : Primrec rawKey := by
  have arity : Primrec (fun e : ℕ × Raw => e.2.1) := Primrec.fst.comp Primrec.snd
  have ops : Primrec (fun e : ℕ × Raw => e.2.2) := Primrec.snd.comp Primrec.snd
  have shape := KernelPass.ComputableSyntax.Shape.primrec_algebra.comp arity ops
  exact arity.pair (((Primrec.fst.comp Primrec.fst).comp shape).pair
    ((Primrec.const 0).pair ((Primrec.const 0).pair Primrec.fst)))

theorem key_width (a W D : ℕ) (ops : List Op) (hi : (Packed.decode (a+1) ops).i = W) :
    rawKey (D,(a+1,ops)) = (a+1,W,0,0,D) := by
  unfold rawKey
  rw [← Packed.decode_shape, show (Packed.decode (a+1) ops).shape.1.1 = W from hi]

/-- Build and install the key on the real, arbitrary padded row, preserving
every record and charging the live row to the volume of the node. -/
theorem compiledRaw : ∃ (R d : ℕ) (c : ℕ × Raw → Cmd), Effective ltr c ∧ 1 ≤ d ∧
    (∀ e, Within R (c e)) ∧
    ∀ (a W : ℕ) (ops : List Op), (Packed.decode (a+1) ops).i = W →
    ∀ (D : ℕ), 4 ≤ a → ∀ (I : Type) (s : I → PhysicalWalshNode.Shape), (∀ i, 0 < (s i).level) →
    ∀ row : I → Tree, Small (allowance (a+1) d ∘ s) row →
    let V := allowance (a+1) d ∘ s
    ClosedRuns (c (D,(a+1,ops))) V V
      (fun i => .fork (send (Header.wire (a+1) (s i))) (row i))
      (fun i => .fork (XorWindow.duskHeader
        (send (tally (Interior.P (a+1) W (s i)),tally (Interior.L (a+1) (s i))))
        (Interior.rows a W (s i)) (Interior.S a (s i)) (s i).w) (row i)) := by
  obtain ⟨R,d,emit,hd,eff,withinC,run⟩ := compiled
  refine ⟨R+1,d,fun e => left (emit (rawKey e)),
    KernelEffectiveFamily.effective_left (eff.comp primrec_rawKey.to_comp),hd,fun e =>
      KernelEffectiveFamily.within_left (Nat.succ_pos _) (RegisterSelect.within_mono (Nat.le_succ R) _ (withinC _)),?_⟩
  intro a W ops hi D ha I s hl row hrow V
  let t (i : I) : World := ⟨a,W,0,0,D,s i⟩
  have key : rawKey (D,(a+1,ops)) = (a+1,W,0,0,D) := key_width _ _ _ ops hi
  obtain ⟨C,prog⟩ := run a W 0 0 D ha
  have h : Scan (emit (a+1,W,0,0,D)) V (fun i => send (descriptor (t i)))
      (fun i => send (keys (t i))) := by
    refine ⟨⟨1,fun i => ?_⟩,⟨C,fun i env park => (prog (s i) (hl i)).1 env park⟩⟩
    change Header.scale (a+1) (s i) ≤ 1*(allowance (a+1) d (s i)+1)
    have q : Header.scale (a+1) (s i)+1 ≤ (Header.scale (a+1) (s i)+1)^d := by
      simpa only [pow_one] using Nat.pow_le_pow_right (n:=Header.scale (a+1) (s i)+1) (by omega) hd
    unfold allowance; omega
  change ClosedRuns (left (emit (rawKey (D,(a+1,ops))))) V V _ _
  rw [key]
  exact (h.park row hrow).closed

end PhysicalWalshCompileInteriorHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorThreshold
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Thresholds for the interior three-field XOR

A single active field on each side of the three native fields pays for
the polynomial table reserve and the sublinear row-interpreter factor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorThreshold

open IntegerMultiplication IntegerMultiplication.Strip NearSquareRoot.Controlled
open XorReserve

theorem factor_pays {I : Type} (ρ : ℝ) (L : I → ℕ) (i : I) :
    2*Spindle.modes (fun j => 3*L j) (τ:=ρ) i ≤ factor ρ (L i) := Nat.le_ceil _

private theorem linear_le_pow {L : ℕ} (six : 6 ≤ L) : 2*(3*L+1) ≤ 2^L := by
  induction L, six using Nat.le_induction with
  | base => decide
  | succ L _ ih => rw [pow_succ]; omega

theorem factor_le_prefix {ρ : ℝ} (upper : ρ ≤ 1) {D Q L P : ℕ}
    (large : cutoff D Q ≤ L) (prefixFits : L ≤ P) : factor ρ L ≤ 2^P := by
  have six := (le_max_left _ _).trans large
  have one : (1:ℝ) ≤ ((3*L+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 3*L+1 by omega)
  have grow := Real.rpow_le_rpow_of_exponent_le one upper
  rw [Real.rpow_one] at grow
  apply Nat.ceil_le.mpr
  calc
    2*((3*L+1 : ℕ):ℝ)^ρ ≤ 2*((3*L+1 : ℕ):ℝ) := mul_le_mul_of_nonneg_left grow (by norm_num)
    _ ≤ (2^P : ℕ) := by exact_mod_cast (linear_le_pow six).trans (Nat.pow_le_pow_right (by decide) prefixFits)

theorem payload_le_suffix {D Q L A : ℕ} (arity : 5 ≤ A) (large : cutoff D Q ≤ L) :
    payloadBits D Q ≤ (A-4)*L :=
  ((le_max_right _ _).trans large).trans (Nat.le_mul_of_pos_left _ (by omega))

end PhysicalWalsh.XorThreshold

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorInterior
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The canonical interior Walsh XOR on one physical lane

The outer prefix is extended to a dyadic interval and the trailing fields
are packed with the full nonbinary suffix. The resulting three-slot XOR
is run on the complete bit tapes before the padded groups are cropped.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Interior

open IntegerMultiplication Code Space PhysicalWalsh SwapPrefix XorThreshold

theorem volume_bound (a W d : ℕ) (s : Shape) : volume a W s ≤ 4*allowance (a+1) d s := by
  have h := (paddedSize_le (a+1) W s).trans (Nat.mul_le_mul_left _ (length_le_count ..))
  have hm := Nat.mul_le_mul_right (2*(s.w+1)) h
  have hc : (count (a+1) s+1)*(s.w+1) ≤ allowance (a+1) d s :=
    (Nat.mul_le_mul_left _ (show s.w+1 ≤ grow (a+1) s.level+s.w+1 by omega)).trans (Nat.le_add_right ..)
  unfold volume; ring_nf at hc hm ⊢; omega

theorem volume_eq (a W : ℕ) (ha : 4 ≤ a) (s : Shape) (hl : 0 < s.level) :
    XorReserve.volume (P (a+1) W s) (3*L (a+1) s) (B a s) (s.suff*(2*(s.w+1))) = volume a W s := by
  rw [volume, ← rows_mul_S (W:=W) ha hl]
  unfold XorReserve.volume rows S
  rw [pow_add]; ring

/-- An XOR only changes its active address. In particular the source row of
any real prefix group belongs to the original, unpadded stream. -/
theorem xorIndex_bound {a W : ℕ} (s : Shape) (positive : 0 < s.level)
    (g : Fin (a+1) × Fin (a+1)) (n : ℕ) :
    xorIndex a g s n < length (a+1) W s ↔ n < length (a+1) W s := by
  let h := (a+1)^(s.level-1)
  let M := 2^((a+1)*(2*h))
  have dim := Header.grid_width W a s positive
  change (a+1)*(2*h)=grow (a+1) s.level at dim
  have span : length (a+1) W s = groups W s*M*s.suff := by
    unfold length inner M; rw [dim,Nat.mul_assoc]
  let y := KernelScaleLayout.rank (KernelPass.xorColumn g ∘ KernelScaleLayout.coord a h s.suff n)
  have small : y.val < M := y.isLt
  have mp : 0<M := Nat.two_pow_pos _
  have div_digit {d x j : ℕ} (hj : j<d) : (x*d+j)/d = x := by
    rw [Nat.mul_comm x d,Nat.mul_add_div (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj,Nat.add_zero]
  have keep : xorIndex a g s n / s.suff / M = n/s.suff/M := by
    change ((n/s.suff/M*M+y.val)*s.suff+n%s.suff)/s.suff/M = _
    rw [div_digit (Nat.mod_lt _ s.suff_pos),div_digit small]
  rw [span,← Nat.div_lt_iff_lt_mul s.suff_pos,← Nat.div_lt_iff_lt_mul mp,keep,
    Nat.div_lt_iff_lt_mul mp,Nat.div_lt_iff_lt_mul s.suff_pos]

theorem actual_output (a W : ℕ) (ha : 4 ≤ a) (s : Shape) (hl : 0 < s.level) (x : Data s) :
    laneFlat (a+1) W s (extend (a+1) W s x ∘ XorSweep.directedRead (L (a+1) s) (S a s)) =
      laneFlat (a+1) W s (xor a (axes a ha) s x) := by
  apply List.map_congr_left
  intro n hn
  have small : n < length (a+1) W s := List.mem_range.mp hn
  have e : xorIndex a (axes a ha) s n = XorSweep.directedRead (L (a+1) s) (S a s) n :=
    XorSweep.xorIndex_interior (by omega) s n
  simp only [Function.comp_apply,← e,xor,extend,ite_eq_left ((xorIndex_bound s hl (axes a ha) n).mpr small)]

end PhysicalWalshNode.Interior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reusing a compact descriptor when the interior pass changes row length -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (Scans.atInput)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileXorRoute (meter)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileXorRoute (finish)

/-- Keep a compact descriptor on the stack across an arbitrary named row
pass. The next pass may crop or extend the row. The three finite coefficients
bound the live descriptor, the initial row, and the intermediate row. -/
theorem Legal.rows_chain {K : Kit} {R : ℕ} (hk : Legal K R) {I : Type} (u : I → Shape)
    (T V : Shape → ℕ) (cost : ∀ s, V s ≤ T s)
    (h : I → Header.Wire) (x y z : I → List Dusk.Pair) {c d : Cmd}
    (first : ClosedRuns c (T ∘ u) (V ∘ u) (fun i => send (h i,x i)) (fun i => send (y i)))
    (second : ClosedRuns d (T ∘ u) (V ∘ u) (fun i => send (h i,y i)) (fun i => send (z i)))
    (Ch Cx Cy : ℕ) (bh : ∀ i, size (h i) ≤ Ch*(V (u i)+1))
    (bx : ∀ i, size (x i) ≤ Cx*(V (u i)+1)) (by_ : ∀ i, size (y i) ≤ Cy*(V (u i)+1)) :
    ClosedRuns (K.chain c d) (T ∘ u) (V ∘ u) (fun i => send (h i,x i)) (fun i => send (z i)) := by
  let m := meter cost
  have before := Scans.atInput (m:=m) (u:=u) hk.saves (fun i => (h i,x i)) (Ch+Cx+1)
    (fun i => by rw [size_prod]; dsimp only; have := bh i; have := bx i
                 change _ ≤ (Ch+Cx+1)*(V (u i)+1); simp only [Nat.add_mul,Nat.one_mul]; omega)
  have run1 : Runs c m 0 u (fun i => send (h i,x i)) (fun i => send (y i)) := Runs.closed first
  have keep := run1.left (fun i => send (h i)) Ch bh
  have middle := Scans.atInput (m:=m) (u:=u) hk.swaps (fun i => (y i,h i)) (Cy+Ch+1)
    (fun i => by rw [size_prod]; dsimp only; have := by_ i; have := bh i
                 change _ ≤ (Cy+Ch+1)*(V (u i)+1); simp only [Nat.add_mul,Nat.one_mul]; omega)
  have run2 : Runs d m 0 u (fun i => send (h i,y i)) (fun i => send (z i)) := Runs.closed second
  exact finish (((before.seq keep).seq middle).seq run2)

end PhysicalWalshCompileXorRoute

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileXorRoute CommonRegisters GeneratorSyntax KernelPass.ComputableSyntax

theorem computable_dimensions : Computable dimensions :=
  Computable.fst.pair ((Computable.fst.comp Computable.fst).comp
    (KernelPass.ComputableSyntax.Shape.primrec_algebra.to_comp.comp Computable.fst Computable.snd))

theorem dimensions_eq (a W : ℕ) (ops : List Op) (hi : (Packed.decode (a+1) ops).i = W) :
    dimensions (a+1,ops) = (a+1,W) := by
  unfold dimensions
  rw [←Packed.decode_shape]
  exact congrArg (fun j => (a+1,j)) hi

/-- Wrap the padding, native rulers, native permutation, and final crop.
Each stage acts on the physical row passed by the previous stage. -/
theorem large_frame_on {K : Kit} {R : ℕ} (hk : Legal K R) {ρ : ℝ} {a W d : ℕ} {pred : PhysicalWalshNode.Shape → Prop}
    (ha : 4 ≤ a) (hd : 1 ≤ d) {pad head native crop : Cmd}
    (nativeRun : NativeOn a W ρ pred native)
    (padRun : let s (i : {t : XorInput W // pred t.shape}) := i.val.shape
      let V := allowance (a+1) d ∘ s
      ClosedRuns pad V V
        (fun i => send (Header.wire (a+1) (s i),laneFlat (a+1) W (s i) i.val.row))
        (fun i => send (Header.wire (a+1) (s i),padded (a:=a) i.val)))
    (headRun : let s (i : {t : XorInput W // pred t.shape}) := i.val.shape
      let V := allowance (a+1) d ∘ s
      ClosedRuns head V V
        (fun i => send (Header.wire (a+1) (s i),padded (a:=a) i.val))
        (fun i => .fork (rawHeader a W (s i)) (send (padded (a:=a) i.val))))
    (cropRun : let s (i : {t : XorInput W // pred t.shape}) := i.val.shape
      let V := allowance (a+1) d ∘ s
      ClosedRuns crop V V
        (fun i => send (Header.wire (a+1) (s i),stream (paddedSize (a+1) W (s i)) (moved (a:=a) i.val)))
        (fun i => send (laneFlat (a+1) W (s i) (moved (a:=a) i.val)))) :
    LargeOn ρ pred d a W ha (pad.join (K.chain (head.join native) crop)) := by
  let u (j : {t : XorInput W // pred t.shape}) := j.val.shape
  let V := allowance (a+1) d
  let T s := V s + extra a W ρ s
  let h i := Header.wire (a+1) (u i)
  let x (i : {t : XorInput W // pred t.shape}) := padded (a:=a) i.val
  let y (i : {t : XorInput W // pred t.shape}) := stream (paddedSize (a+1) W (u i)) (moved (a:=a) i.val)
  let z (i : {t : XorInput W // pred t.shape}) := laneFlat (a+1) W (u i) (moved (a:=a) i.val)
  have ss (i : {t : XorInput W // pred t.shape}) : V (u i) ≤ T (u i) := Nat.le_add_right ..
  have first : ClosedRuns head (T ∘ u) (V ∘ u) (fun i => send (h i,x i))
      (fun i => .fork (rawHeader a W (u i)) (send (x i))) :=
    headRun.mono ss (fun _ => le_rfl)
  have body : EffectiveBoundedTask.Runs native (T ∘ u) (V ∘ u)
      (fun i => .fork (rawHeader a W (u i)) (send (x i))) (fun i => send (y i)) := by
    apply EffectiveBoundedTask.Runs.bound (show EffectiveBoundedTask.Runs native _ _ _ _ from nativeRun) 1 4
    · intro i; change extra a W ρ (u i)+1 ≤ 1*(V (u i)+extra a W ρ (u i)+1); omega
    · intro i; change volume a W (u i)+1 ≤ 4*(V (u i)+1)
      have hv := volume_bound a W d (u i)
      change volume a W (u i) ≤ 4*V (u i) at hv
      omega
  have two := EffectiveBoundedTask.Runs.sequence first body
  have next := cropRun.mono ss (fun _ => le_rfl)
  have linked := hk.rows_chain u T V (fun s => Nat.le_add_right ..) h x y z two next 1 17 17
    (fun i => by
      change Header.scale (a+1) (u i) ≤ 1*(V (u i)+1)
      have e := Nat.pow_le_pow_right (n:=Header.scale (a+1) (u i)+1) (by omega) hd
      rw [pow_one] at e
      have q : (Header.scale (a+1) (u i)+1)^d ≤ V (u i) := Nat.le_add_left ..
      omega)
    (fun i => (stream_cost (a+1) W d (u i) _ (extend (a+1) W (u i) i.val.row) le_rfl).trans (by dsimp only [V]; omega))
    (fun i => (stream_cost (a+1) W d (u i) _ (moved (a:=a) i.val) le_rfl).trans (by dsimp only [V]; omega))
  have assembled := EffectiveBoundedTask.Runs.sequence (padRun.mono ss (fun _ => le_rfl)) linked
  change ClosedRuns _ (T ∘ u) (V ∘ u) _ _
  have eqn (i : {t : XorInput W // pred t.shape}) : z i = laneFlat (a+1) W (u i) (PhysicalWalshNode.xor a (axes a ha) (u i) i.val.row) :=
    actual_output a W ha (u i) i.val.positive i.val.row
  change ClosedRuns _ (T ∘ u) (V ∘ u) _ (fun i => send (z i)) at assembled
  rw [show (fun i => send (z i)) = (fun i => send (laneFlat (a+1) W (u i)
    (PhysicalWalshNode.xor a (axes a ha) (u i) i.val.row))) from funext fun i => congrArg send (eqn i)] at assembled
  exact assembled

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorEnds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Termination of the compiled interior pass for arbitrary native clocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileXorRoute PhysicalWalshCompile

private theorem from_scans {I X Y : Type} [Codec X] [Codec Y] {c : Cmd} {f : X → Y}
    (h : Scans c f) (x : I → X) : Ends c (fun i => send (x i)) (fun i => send (f (x i))) := by
  obtain ⟨C,run⟩ := h
  exact ⟨fun i => size (x i),fun i => size (x i),C,fun i => run (x i)⟩

private theorem join_ends {I : Type} {q r v : I → Tree} {c d : Cmd}
    (h : Ends c q r) (g : Ends d r v) : Ends (c.join d) q v := by
  obtain ⟨_,_,run⟩ := h
  obtain ⟨_,_,run'⟩ := g
  exact ⟨_,_,AgendaOps.compose run run'⟩

private theorem left_ends {I : Type} {q r : I → Tree} {c : Cmd} (h : Ends c q r) (v : I → Tree) :
    Ends (left c) (fun i => .fork (q i) (v i)) (fun i => .fork (r i) (v i)) := by
  obtain ⟨_,_,run⟩ := h
  exact ⟨_,_,AgendaOps.left run v⟩

/-- The same two scans preserve a descriptor even if the intervening
native program takes an input-dependent amount of work. -/
private theorem chain_ends {K : Kit} {R : ℕ} (kit : Legal K R) {I : Type}
    (h : I → Header.Wire) (x y z : I → List Dusk.Pair) {c d : Cmd}
    (first : Ends c (fun i => send (h i,x i)) (fun i => send (y i)))
    (second : Ends d (fun i => send (h i,y i)) (fun i => send (z i))) :
    Ends (K.chain c d) (fun i => send (h i,x i)) (fun i => send (z i)) :=
  join_ends (join_ends (join_ends (from_scans kit.saves (fun i => (h i,x i)))
    (left_ends first (fun i => send (h i)))) (from_scans kit.swaps (fun i => (y i,h i)))) second

theorem large_frame_total {K : Kit} {R a W : ℕ} (hk : Legal K R)
    (ha : 4 ≤ a) {pred : PhysicalWalshNode.Shape → Prop} {pad head core crop : Cmd}
    (nativeRun : NativeTotalOn a W pred core)
    (padRun : let s (i : {t : XorInput W // pred t.shape}) := i.val.shape
      Ends pad (fun i => send (Header.wire (a+1) (s i),laneFlat (a+1) W (s i) i.val.row))
        (fun i => send (Header.wire (a+1) (s i),padded (a:=a) i.val)))
    (headRun : let s (i : {t : XorInput W // pred t.shape}) := i.val.shape
      Ends head (fun i => send (Header.wire (a+1) (s i),padded (a:=a) i.val))
        (fun i => .fork (rawHeader a W (s i)) (send (padded (a:=a) i.val))))
    (cropRun : let s (i : {t : XorInput W // pred t.shape}) := i.val.shape
      Ends crop (fun i => send (Header.wire (a+1) (s i),stream (paddedSize (a+1) W (s i)) (moved (a:=a) i.val)))
        (fun i => send (laneFlat (a+1) W (s i) (moved (a:=a) i.val)))) :
    TotalOn a W ha pred (pad.join (K.chain (head.join core) crop)) := by
  let s (i : {t : XorInput W // pred t.shape}) := i.val.shape
  let x (i : {t : XorInput W // pred t.shape}) := padded (a:=a) i.val
  let y (i : {t : XorInput W // pred t.shape}) := stream (paddedSize (a+1) W (s i)) (moved (a:=a) i.val)
  let z (i : {t : XorInput W // pred t.shape}) := laneFlat (a+1) W (s i) (moved (a:=a) i.val)
  have run := join_ends padRun (chain_ends hk (fun i => Header.wire (a+1) (s i)) x y z
    (join_ends headRun nativeRun) cropRun)
  have eqn (i : {t : XorInput W // pred t.shape}) : z i =
      laneFlat (a+1) W (s i) (PhysicalWalshNode.xor a (axes a ha) (s i) i.val.row) :=
    actual_output a W ha (s i) i.val.positive i.val.row
  simp only [eqn] at run
  exact run

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefixCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.strip_payload _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorLarge
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the complete large canonical XOR on a real Walsh row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileXorRoute CommonRegisters GeneratorSyntax KernelPass.ComputableSyntax

/-- The compiler inserts the packing rulers and pads the row before the selected
native gate. Its file, register bound and descriptor degree work for every
admission predicate. The same file inherits both the sharp estimate and
termination with arbitrary input-dependent bounds. -/
theorem compileOnTotal {J : Type} [Primcodable J] (raw : J → Raw)
    (core : J → Cmd) (rawComp : Computable raw)
    (eff : Effective ltr core) (N : ℕ) (reg : ∀ j, Within N (core j)) :
    ∃ (emit : J → Cmd) (M d : ℕ), Effective ltr emit ∧ 1 ≤ d ∧
      (∀ j, Within M (emit j)) ∧ ∀ j a W ops (ha : 4 ≤ a),
      raw j = (a+1,ops) → (Packed.decode (a+1) ops).i = W →
      ∀ pred : PhysicalWalshNode.Shape → Prop,
        (∀ ρ : ℝ, NativeOn a W ρ pred (core j) → LargeOn ρ pred d a W ha (emit j)) ∧
        (NativeTotalOn a W pred (core j) → TotalOn a W ha pred (emit j)) := by
  obtain ⟨H,e,headers,he,epos,hr,hrun⟩ := PhysicalWalshCompileInteriorHeader.compiledRaw
  obtain ⟨P,_,pr⟩ := SwapPrefixCmd.within
  obtain ⟨K,R,kit⟩ := exists_kit
  let M := max (max N H) (max R P)
  let d := max e SwapPrefixCmd.degree
  have n : N ≤ M := (le_max_left ..).trans (le_max_left ..)
  have h : H ≤ M := (le_max_right ..).trans (le_max_left ..)
  have r : R ≤ M := (le_max_left ..).trans (le_max_right ..)
  have p : P ≤ M := (le_max_right ..).trans (le_max_right ..)
  let key j := dimensions (raw j)
  let head j := headers (0,raw j)
  let emit j := (SwapPrefixCmd.pre (key j)).join
    (K.chain ((head j).join (core j)) (SwapPrefixCmd.post (key j)))
  have dims : Computable key := computable_dimensions.comp rawComp
  have headEff : Effective ltr head := he.comp ((Computable.const 0).pair rawComp)
  have preEff : Effective ltr (fun j => SwapPrefixCmd.pre (key j)) := SwapPrefixCmd.effective_pre.comp dims
  refine ⟨emit,M,d,preEff.join
    (K.effective_chain (headEff.join eff) (SwapPrefixCmd.effective_post.comp dims)),
    epos.trans (le_max_left ..),fun j => ⟨RegisterSelect.within_mono p _ (pr _).1,
      kit.within_chain r ⟨RegisterSelect.within_mono h _ (hr _),RegisterSelect.within_mono n _ (reg _)⟩
      (RegisterSelect.within_mono p _ (pr _).2)⟩,?_⟩
  intro j a W ops ha eqn width pred
  let u (i : {t : XorInput W // pred t.shape}) := i.val.shape
  let x (i : {t : XorInput W // pred t.shape}) := i.val.row
  have decoded : key j = (a+1,W) := by rw [show key j=dimensions (raw j) from rfl,eqn,dimensions_eq a W ops width]
  have hd : 1 ≤ d := epos.trans (le_max_left ..)
  have pd i : allowance (a+1) SwapPrefixCmd.degree (u i) ≤ allowance (a+1) d (u i) :=
    allowance_mono (le_max_right ..) (u i)
  have ed i : allowance (a+1) e (u i) ≤ allowance (a+1) d (u i) :=
    allowance_mono (le_max_left ..) (u i)
  let row (i : {t : XorInput W // pred t.shape}) := send (padded (a:=a) i.val)
  have small : PhysicalWalshCompile.Small (allowance (a+1) e ∘ u) row := by
    refine ⟨17,fun i => ?_⟩
    have bound := stream_cost (a+1) W e (u i) _ (extend (a+1) W (u i) (x i)) le_rfl
    change size (stream (paddedSize (a+1) W (u i)) (extend (a+1) W (u i) (x i))) ≤ _
    change _ ≤ 17*(allowance (a+1) e (u i)+1)
    omega
  have prep := hrun a W ops width 0 ha _ u (fun i => i.val.positive) row small
  dsimp only [emit,head]
  rw [decoded,eqn]
  have pre := (SwapPrefixCmd.pre_runs (a+1) W u x).mono pd pd
  have headRun := prep.mono ed ed
  have post := (SwapPrefixCmd.post_runs (a+1) W u (fun i => moved (a:=a) i.val)).mono pd pd
  exact ⟨fun ρ coreRun => large_frame_on kit ha hd coreRun pre headRun post,
    fun total => large_frame_total kit ha total ⟨_,_,pre⟩ ⟨_,_,headRun⟩ ⟨_,_,post⟩⟩

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorCodecCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed physical packing and unpacking commands shared by every Walsh plan -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Space EffectiveBoundedTask PhysicalWalshSwapCodec

variable {I : Type} (n s w : I → ℕ) (x : (i:I) → ℕ → Dusk.Grain (w i))
    (hn : ∀ i, 0 < n i) (hs : ∀ i, 0 < s i)

include hn hs in
theorem packRuns :
    let V i := (n i*s i+1)*(w i+1)
    EffectiveBoundedTask.Runs packCmd V V (fun i => send ((tally (n i),tally (s i*(2*(w i+1)))),
      (List.range (n i*s i)).map (Dusk.mark ∘ x i)))
      (fun i => send ((List.range (n i)).map (payload (s i) (x i)))) := by
  let pick (i:I) : Packet := ⟨n i,hn i,s i,hs i,w i,x i⟩
  exact (show EffectiveBoundedTask.Runs packCmd _ _ _ _ from packTask.choose_spec).on pick

include hn hs in
theorem unpackRuns :
    let V i := (n i*s i+1)*(w i+1)
    EffectiveBoundedTask.Runs unpackCmd V V (fun i => send ((tally (n i*s i),tally (2*(w i+1))),
      (List.range (n i)).map (payload (s i) (x i))))
      (fun i => send ((List.range (n i*s i)).map (Dusk.mark ∘ x i))) := by
  let pick (i:I) : Packet := ⟨n i,hn i,s i,hs i,w i,x i⟩
  exact (show EffectiveBoundedTask.Runs unpackCmd _ _ _ _ from unpackTask.choose_spec).on pick

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorFrameCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generated command for packing, permuting, and unpacking a Walsh row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code CommonRegisters KernelEffectiveFamily GeneratorSyntax Filter Space PhysicalWalshGrid

theorem threeCmd_effective {P : Type} [Primcodable P] {f g h : P → Cmd}
    (hf : Effective ltr f) (hg : Effective ltr g) (hh : Effective ltr h) :
    Effective ltr (fun p => threeCmd (f p) (g p) (h p)) :=
  (((((effective_const ltr framePackCmd).join (effective_left hf)).join
    (effective_const ltr frameGateCmd)).join (effective_left hg)).join
    (effective_const ltr frameUnpackCmd)).join hh

/-- The three fixed key rearrangements need a constant number of registers
independent of all three emitted subcommands. -/
theorem threeCmd_within : ∃ B : ℕ, 0 < B ∧ ∀ R, B ≤ R → ∀ f g h : Cmd,
    Within R f → Within R g → Within R h → Within R (threeCmd f g h) := by
  obtain ⟨B,three,pack,gate,unpack⟩ := ((eventually_ge_atTop 3).and
    ((RegisterSelect.within_eventually framePackCmd).and
      ((RegisterSelect.within_eventually frameGateCmd).and (RegisterSelect.within_eventually frameUnpackCmd)))).exists
  refine ⟨B,by omega,fun R le f g h hf hg hh => ?_⟩
  have enough : 1 ≤ R := by omega
  exact ⟨⟨⟨⟨⟨RegisterSelect.within_mono le _ pack,within_left enough hf⟩,RegisterSelect.within_mono le _ gate⟩,
    within_left enough hg⟩,RegisterSelect.within_mono le _ unpack⟩,hh⟩

private theorem easyRuns {X A B : Type} [Codec A] [Codec B] {c : Cmd} {f : A → B} (b : X → ℕ)
    (hf : ∃ C : ℕ, ∀ x env, Fits.value env c 0 (send x) (send (f x)) (C*(size x+1)))
    (x : X → A) (C : ℕ) (h : ∀ t, size (x t) ≤ C*(b t+1)) :
    EffectiveBoundedTask.Runs c b b (fun t => send (x t)) (fun t => send (f (x t))) := by
  obtain ⟨D,hf⟩ := hf
  have run : EffectiveBoundedTask.Runs c (fun t => size (x t)) (fun t => (send (x t)).count + size (x t))
      (fun t => send (x t)) (fun t => send (f (x t))) :=
    EffectiveBoundedTask.Runs.of_time ⟨D,fun t => hf (x t)⟩
  apply EffectiveBoundedTask.Runs.explicit_bound run (C+1) (C+C+1) <;> intro t
  · rw [Nat.succ_mul]; have := h t; omega
  · change size (x t)+size (x t)+1 ≤ _
    rw [Nat.succ_mul, Nat.add_mul]; have := h t; omega

/-- Run exactly the three supplied files in one arena. Only the middle call
may exceed the linear scan time. -/
theorem threeKeysNamed {I : Type} {time space : I → ℕ} (fits : ∀ i, space i ≤ time i)
    {a h b p x y q : I → Tree} {c d e : Cmd}
    (first : EffectiveBoundedTask.Runs c space space (fun i => .fork (a i) (p i)) x)
    (middle : EffectiveBoundedTask.Runs d time space (fun i => .fork (h i) (x i)) y)
    (last : EffectiveBoundedTask.Runs e space space (fun i => .fork (b i) (y i)) q) :
    EffectiveBoundedTask.Runs (threeCmd c d e) time space
      (fun i => .fork (.fork (a i) (.fork (h i) (b i))) (p i)) q :=
  by
  obtain ⟨A,Aa⟩ := first.task.endpointSize
  obtain ⟨H,Hh⟩ := middle.task.endpointSize
  obtain ⟨B,Bb⟩ := last.task.endpointSize
  let K := A+H+B+5
  have parts i := And.intro (Aa i) (And.intro (Hh i) (Bb i))
  simp only [Tree.count,max_le_iff] at parts
  let v (i:I) := ((a i,(h i,b i)),p i)
  have init := easyRuns (c := framePackCmd) (f := framePack) space easy_framePack.choose_spec v K (fun i => by
    have := parts i; dsimp only [v]; simp only [size_prod]; change _ ≤ (A+H+B+5)*(space i+1)
    simp only [Nat.add_mul,size,send,id_eq]; omega)
  have packed := EffectiveBoundedTask.Runs.explicit_left first (fun i => .fork (h i) (b i))
  let v' (i:I) := (x i,(h i,b i))
  have prep := easyRuns (c := frameGateCmd) (f := frameGate) space easy_frameGate.choose_spec v' K (fun i => by
    have := parts i; dsimp only [v']; simp only [size_prod]; change _ ≤ (A+H+B+5)*(space i+1)
    simp only [Nat.add_mul,size,send,id_eq]; omega)
  have body := EffectiveBoundedTask.Runs.explicit_left middle b
  have restore := easyRuns (c := frameUnpackCmd) (f := frameUnpack) space easy_frameUnpack.choose_spec
    (fun i => (y i,b i)) K (fun i => by
      have := parts i; simp only [size_prod]; change _ ≤ (A+H+B+5)*(space i+1)
      simp only [Nat.add_mul,size,send,id_eq]; omega)
  have full := EffectiveBoundedTask.Runs.explicit_compose (EffectiveBoundedTask.Runs.explicit_compose
    (EffectiveBoundedTask.Runs.explicit_compose (EffectiveBoundedTask.Runs.explicit_compose
      (EffectiveBoundedTask.Runs.explicit_compose init packed) prep) body) restore) last
  unfold threeCmd
  apply EffectiveBoundedTask.Runs.explicit_bound full 6 (K+1)
  · intro i
    have := fits i
    change space i + space i + space i + time i + space i + space i + 1 ≤ _
    omega
  · intro i
    have := parts i
    change max (max (max (max (max _ _) _) _) _) _ + 1 ≤ (A+H+B+5+1)*(space i+1)
    simp only [Tree.count,Nat.add_mul]
    omega

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorDuskCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a named packed XOR into the physical Dusk record command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Strip Space EffectiveBoundedTask CommonRegisters GeneratorSyntax Filter
open Controlled.PositionProgram XorSweep
noncomputable section

theorem duskCmd_effective {P : Type} [Primcodable P] {c : P → Cmd}
    (h : Effective ltr c) : Effective ltr (fun p => duskCmd (c p)) :=
  threeCmd_effective (effective_const _ _) h (effective_const _ _)

theorem duskCmd_within (R : ℕ) : ∃ K, 0 < K ∧ ∀ c, Within R c → Within K (duskCmd c) := by
  obtain ⟨B,_,wrap⟩ := threeCmd_within
  obtain ⟨K,h,p,u⟩ := ((eventually_gt_atTop (max R B)).and
    ((RegisterSelect.within_eventually packCmd).and (RegisterSelect.within_eventually unpackCmd))).exists
  refine ⟨K,by omega,fun c hc => wrap K (by omega) _ _ _ p (RegisterSelect.within_mono (by omega) _ hc) u⟩

/-- The generated command acts on the raw ordered words, with time and
workspace inherited from the named core provided that it can scan its input. -/
theorem duskOfGateNamed {I : Type} (P L S w : I → ℕ) (hs : ∀ i, 0 < S i)
    (h : I → Tree) (time space : I → ℕ) (dom : ∀ i, space i ≤ time i)
    (x : (i:I) → ℕ → Dusk.Grain (w i))
    (io : ∀ i, (2^(P i+3*L i)*S i+1)*(w i+1) ≤ space i)
    {c : Cmd}
    (inner : EffectiveBoundedTask.Runs c time space
      (fun i => .fork (h i) (store (Series.natural (S i*(2*(w i+1)))) (duskRow (P:=P i) (L:=L i) (x i))))
      (fun i => store (Series.natural (S i*(2*(w i+1))))
        (duskRow (P:=P i) (L:=L i) (x i) ∘ directed (gate (L i))))) :
    EffectiveBoundedTask.Runs (duskCmd c) time space
      (fun i => .fork (duskHeader (h i) (2^(P i+3*L i)) (S i) (w i))
        (send ((List.range (2^(P i+3*L i)*S i)).map (Dusk.mark ∘ x i))))
      (fun i => send ((List.range (2^(P i+3*L i)*S i)).map
        (Dusk.mark ∘ x i ∘ directedRead (L i) (S i)))) := by
  let n i := 2^(P i+3*L i)
  let y i := x i ∘ directedRead (L i) (S i)
  have pk := (packRuns n S w x (fun _ => Nat.two_pow_pos _) hs).mono io io
  have un := (unpackRuns n S w y (fun _ => Nat.two_pow_pos _) hs).mono io io
  apply threeKeysNamed dom pk _ un
  simpa only [store_row,store_result (hs _)] using inner

end
end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorForestCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named commands for the aligned XOR opcode schedule

A single header program prepares the annotated forest on the initial parameter
family. Every restricted call uses this same program and a three-register
tail loop around the supplied native opcode interpreter.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Strip Space EffectiveBoundedTask CommonRegisters GeneratorSyntax
open Controlled Controlled.PositionPreparation Controlled.PositionProgram

namespace XorForest

variable {X : Type} {r : Regime X}

theorem programCmd_effective {P : Type} [Primcodable P] {prep stage : P → Cmd}
    (hp : Effective ltr prep) (hs : Effective ltr stage) :
    Effective ltr (fun p => programCmd (prep p) (stage p)) :=
  (KernelEffectiveFamily.effective_left hp).join (RegisterTagFold.effective hs)

theorem programCmd_within {R : ℕ} (hR : 3 ≤ R) {prep stage : Cmd}
    (hp : Within R prep) (hs : Within R stage) : Within R (programCmd prep stage) :=
  ⟨KernelEffectiveFamily.within_left (by omega) hp,RegisterTagFold.within hR _ hs⟩

end XorForest
end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorGateCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named gate interpreter for a native Walsh XOR

The emitted program reads a forest of actual native instructions. Each
instruction enters the supplied stage with the original global header and
the current record array. The forest program and its degree are fixed once
for the entire joint parameter domain.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Space Controlled Controlled.PositionProgram XorReserve CommonRegisters GeneratorSyntax Filter

section Geometry
variable {X : Type} (r : Regime X) (k : X → ℕ) (hk : Realizes r k)

theorem gateCmd_effective {P : Type} [Primcodable P] {stage : P → Cmd} (hs : Effective ltr stage) :
    Effective ltr (fun p => gateCmd r k hk (stage p)) :=
  XorForest.programCmd_effective (effective_const _ _) hs

theorem gateCmd_within (R : ℕ) : ∃ S : ℕ, 0 < S ∧ ∀ stage : Cmd, Within R stage →
    Within S (gateCmd r k hk stage) := by
  obtain ⟨S,room,h₃,prep⟩ := ((eventually_ge_atTop R).and ((eventually_ge_atTop 3).and
    (RegisterSelect.within_eventually (XorForest.prepCmd (instructionTable r k hk))))).exists
  exact ⟨S,by omega,fun stage h => XorForest.programCmd_within h₃ prep (RegisterSelect.within_mono room stage h)⟩

end Geometry

/-- Preparing and folding the opcode forest gives the same source for every
restriction of the joint input domain and every certified reserve of cells. -/
theorem boundedGateOnNamed {X : Type} {r : Regime X} (P k : X → ℕ) (hk : Realizes r k)
    {U : X → Type} (u : (x:X) → Series (U x)) {ρ : ℝ} {d : ℕ} {stage : Cmd}
    (stages : StagesAt r P k u ρ d stage) :
    GateAt r P k u ρ (max d (forestDegree r k hk)) (gateCmd r k hk stage) := by
  intro Y select B m Q factor lengths scale pos low rate high V T
  have degree j y (hj : j ≤ max d (forestDegree r k hk)) : payloadBits j (Q y) ≤ B y :=
    (Nat.mul_le_mul_right (Nat.clog 2 (Q y+1)) hj).trans (low y)
  have reserve y : (r.scale (select y)+1)^(forestDegree r k hk) ≤ V y := by
    have cap := polynomial_le_pack (scale y) (pos y) (degree (forestDegree r k hk) y (le_max_right ..))
    apply cap.trans
    change pack (B y) (m y) ≤ volume (P (select y)) (k (select y)) (B y) (m y)
    rw [← rows_volume]
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (k (select y)))).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  exact (XorForest.boundedProgramOnNamed k (fun x => guardWidth (k x)) (instructionTable r k hk)).choose_spec
    select (fun y f => store (u (select y)) f) V factor 5
    (fun _ => by unfold guardWidth; omega) reserve
    (fun y f => store_size _ f (lengths y) (pos y))
    (stages select B m Q factor lengths scale pos (fun y => degree d y (le_max_left ..)) rate high)

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSelector
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.strip_payload _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the interior XOR branch from the compact descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Staff Strip Carry Space PhysicalWalsh
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (recordWidth)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header (pref)

/-- Recover the serialized descriptor size from its five fields. -/
theorem scaleFigureOf {I : Type} {r : Regime I} (A : I → ℕ) (s : I → Shape)
    (level : Realizes r (fun t => (s t).level)) (active : Realizes r (fun t => grow (A t) (s t).level))
    (width : Realizes r (fun t => (s t).w+1)) (pref : Figure r (fun t => (s t).pref))
    (suff : Figure r (fun t => (s t).suff)) : Figure r (fun t => Header.scale (A t) (s t)) := by
  have counts := (((level.plus active).plus width).plus ((pref.added (Figure.natural 1)).short_log)).plus
    ((suff.added (Figure.natural 1)).short_log)
  have out := ((Realizes.fix 2).times counts).plus (Realizes.fix 9)
  exact (funext (fun t => Header.scale_exact (A t) (s t))) ▸ Figure.of_spoken out

/-- Classify the large-window case from the available descriptor fields. -/
theorem hasComparison {I : Type} {r : Regime I} {D Q L : I → ℕ}
    (degree : Realizes r D) (scale : Figure r Q) (width : Realizes r L) :
    r.Has (fun t => decide (XorThreshold.cutoff (D t) (Q t) ≤ L t)) := by
  have bits := (scale.added (Figure.natural 1)).short_log
  have cut : Figure r (fun t => XorThreshold.cutoff (D t) (Q t)) :=
    (Figure.natural 6).maximum (Figure.of_spoken (degree.times bits))
  have end_ := (Figure.of_spoken width).added (Figure.natural 1)
  obtain ⟨f,hf,iff⟩ := cut.compare_ end_
  have eq : f = fun t => decide (XorThreshold.cutoff (D t) (Q t) ≤ L t) := by
    funext s
    have h := iff s
    cases flag : f s <;> simp [flag] at h <;> simp <;> omega
  exact eq ▸ hf

private theorem easy_unpack : Easy unpack := by unfold unpack; fun_prop

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorSquare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Inflating the costed width does not alter the physical record stream. -/
theorem virtual_volume (P k B e m : ℕ) :
    volume P k (B+e) m = 2^e*volume P k B m := by
  simp only [XorReserve.volume,pow_add]
  ring

theorem virtual_clock (ρ : ℝ) (P k B e m L : ℕ) :
    gateClock ρ L (volume P k (B+e) m)+1 ≤ (2^e+1)*(gateClock ρ L (volume P k B m)+1) := by
  rw [virtual_volume]
  dsimp only [gateClock]
  ring_nf
  omega

/-- A bound proved for a fixed extra analytic width is a bound for the
true volume with the identical command and a larger hidden constant. -/
theorem actual_runs {I : Type} {c : Cmd} (ρ : ℝ) (P k B m L : I → ℕ) (e : ℕ)
    (q r : I → Tree)
    (wide : EffectiveBoundedTask.Runs c (fun i => gateClock ρ (L i) (volume (P i) (k i) (B i+e) (m i)))
      (fun i => volume (P i) (k i) (B i+e) (m i)) q r) :
    EffectiveBoundedTask.Runs c (fun i => gateClock ρ (L i) (volume (P i) (k i) (B i) (m i)))
      (fun i => volume (P i) (k i) (B i) (m i)) q r := by
  apply wide.bound (2^e+1) (2^e+1)
  · exact fun i => virtual_clock ρ (P i) (k i) (B i) e (m i) (L i)
  · intro i; rw [virtual_volume,Nat.succ_mul,Nat.mul_add]; omega

end PhysicalWalsh.XorSquare

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorNativeFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a family of named native gates for the large Walsh interior -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space Strip PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileSwapRulers (World)
open PhysicalWalshCompileInteriorHeader (nativeRegime native_scale_le)
open Controlled.PositionProgram PhysicalWalsh.XorThreshold CommonRegisters GeneratorSyntax

/-- Execute on a shape class satisfying the two native capacity inequalities.
The extra cost width is a constant of the named program. The row, the native
header and the enclosing time and space functions use their actual widths. -/
theorem nativeOfGateOn {ρ : ℝ} {D : ℕ} {c : Cmd} (gate : WorldGate ρ D c)
    (a W e : ℕ) (ha : 4 ≤ a) (pred : Shape → Prop)
    (reserve : ∀ s, pred s → Controlled.payloadBits D (Header.scale (a+1) s) ≤ B a s + e)
    (prefixSize : ∀ s, pred s → factor ρ (L (a+1) s) ≤ 2^P (a+1) W s) :
    NativeOn a W ρ pred (XorWindow.duskCmd c) := by
  let I := {u : XorInput W // pred u.shape}
  let s (i : I) := i.val.shape
  let pick (i : I) : World := ⟨a,W,0,0,D,s i⟩
  let p (i : I) := P (a+1) W (s i)
  let l (i : I) := L (a+1) (s i)
  let stride (i : I) := S a (s i)
  let width (i : I) := (s i).w
  let x (i : I) := extend (a+1) W (s i) i.val.row
  let bits (i : I) := B a (s i)
  let m (i : I) := (s i).suff*(2*(width i+1))
  let q (i : I) := Header.scale (a+1) (s i)
  let price (i : I) := factor ρ (l i)
  let v (i : I) := XorReserve.volume (p i) (3*l i) (bits i) (m i)
  let time (i : I) := gateClock ρ (l i) (v i)
  have vg (i : I) : v i = volume a W (s i) := volume_eq a W ha (s i) i.val.positive
  have shape (i : I) : 2^(p i+3*l i)*stride i = paddedSize (a+1) W (s i) :=
    rows_mul_S (W:=W) ha i.val.positive
  have positive (i : I) : 0 < stride i := Nat.mul_pos (s i).suff_pos (Nat.two_pow_pos _)
  have cost (i : I) : v i ≤ time i := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < 4+3*Controlled.guardWidth (3*l i))).trans (Nat.le_succ _))
  have io (i : I) : (2^(p i+3*l i)*stride i+1)*(width i+1) ≤ v i := by
    rw [shape,vg]
    have pos := Nat.mul_pos (Nat.two_pow_pos (p i+3*l i)) (positive i)
    rw [shape] at pos
    have b := Nat.mul_le_mul_right (width i+1)
      (show paddedSize (a+1) W (s i)+1 ≤ paddedSize (a+1) W (s i)*2 by omega)
    simpa only [Interior.volume,width,Nat.mul_assoc] using b
  have stage := gate pick (fun i => bits i+e) m q price
    (fun i => by
      rw [worldRow,Series.count_natural]
      apply le_trans (b:=XorReserve.pack (bits i) (m i)) _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right ..)))
      apply le_of_eq
      change ((s i).suff*2^(bits i))*(2*((s i).w+1)) = 2^(bits i)*m i
      dsimp only [m,width] <;> ring)
    (fun i => native_scale_le (pick i) ha i.val.positive) (fun i => Nat.mul_pos (s i).suff_pos (by omega))
    (fun i => reserve (s i) i.property)
    (fun i => factor_pays ρ worldSlot (pick i))
    (fun i => prefixSize (s i) i.property)
  let selectRow (i : I) : (j:I) × XorWindow.Input (worldPrefix (pick j)) (worldBits (pick j)) (Fin (worldCells (pick j))) :=
    ⟨i,XorWindow.duskRow (P:=p i) (L:=l i) (S:=stride i) (x i)⟩
  have body := stage.on selectRow
  have pass := XorWindow.duskOfGateNamed p l stride width positive (fun i => nativeRegime.header (pick i))
    time v cost x io (c:=c) (by
      apply XorSquare.actual_runs ρ p (fun i => 3*l i) bits m l e
      obtain ⟨C,body⟩ := body
      refine ⟨C,fun i env park base room => ?_⟩
      have fit := body i env park base room
      dsimp only [Function.comp_apply,selectRow,worldBits] at fit
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at fit
      exact fit)
  have tEq (i : I) : time i = extra a W ρ (s i) := congrArg (gateClock ρ (l i)) (vg i)
  obtain ⟨C,pass⟩ := pass
  refine ⟨C,fun i env park base room => ?_⟩
  have run := pass i env park base room
  dsimp only at run
  rw [tEq,vg,shape] at run
  exact run

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileTie
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective closure of the physical Walsh recursion

The physical program reads the tag in the query before running the base case
or the open successor. The emitted files contain the enclosing tie in every
recursive site's lexical scope.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax PhysicalWalsh

variable {J : Type} [Primcodable J]

private theorem effective_splitRoot (z : ℕ) (f : J → Bool → Cmd) (p : J → Cmd)
    (hf : ∀ b, Effective ltr (fun j => f j b)) (hp : Effective ltr p) :
    Effective ltr (fun j => splitRoot z (f j) (p j)) := by
  unfold splitRoot
  apply effective_look ltr (Computable.const z)
  intro a
  apply (effective_const ltr (.pop z)).join
  rcases a with _|(_|_|_)
  · exact effective_const _ _
  · exact hf _
  · exact hp
  · exact effective_const _ _

/-- Both branches use the same data-register assignment at all recursion levels. -/
theorem tied_within {N : ℕ} (hN : 0 < N) {base step : Cmd} (hb : Within N base) (hs : Within N step) :
    Within N (.tie (decodeBit base step)) := by
  change Within N (splitRoot 0 _ _)
  exact RegisterWitness.splitRoot_within.mpr ⟨hN,trivial,trivial,
    RegisterWitness.splitRoot_within.mpr ⟨hN,hb,hs,trivial⟩⟩

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical two-way choice with separate time and space bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Space PhysicalWalsh GeneratorSyntax CommonRegisters

/-- Run the command selected by the bit at the head of the packet. Each
command needs to handle only the requests which take its branch. -/
theorem chooseNamed {X : Type} (P : X → Prop) [DecidablePred P] {T S : X → ℕ} {q r : X → Tree}
    {c d : Cmd} (small : ClosedRuns c (T ∘ Subtype.val) (S ∘ Subtype.val)
      (fun x : {x // ¬ P x} => q x.val) (r ∘ Subtype.val))
    (large : ClosedRuns d (T ∘ Subtype.val) (S ∘ Subtype.val)
      (fun x : {x // P x} => q x.val) (r ∘ Subtype.val)) :
    ClosedRuns (decodeBit c d) T S (fun x => .fork (.atom (decide (P x))) (q x)) r := by
  obtain ⟨E,es⟩ := (show BoundedTask _ _ _ _ from ⟨c,small⟩).endpointSize
  obtain ⟨F,ef⟩ := (show BoundedTask _ _ _ _ from ⟨d,large⟩).endpointSize
  obtain ⟨C,hc⟩ := small
  obtain ⟨D,hd⟩ := large
  let K := C+D+E+F+8
  refine ⟨K,fun x env parked base hpark => ?_⟩
  have bound : (q x).count ≤ (E+F)*(S x+1) := by
    rw [Nat.add_mul]
    by_cases h : P x
    · have v := (Nat.le_max_left ..).trans (ef ⟨x,h⟩)
      change (q x).count ≤ F*(S x+1) at v
      omega
    · have v := (Nat.le_max_left ..).trans (es ⟨x,h⟩)
      change (q x).count ≤ E*(S x+1) at v
      omega
  have tagged : DeckCap (base+K*(S x+1)) (pile 0 (.fork (.atom (decide (P x))) (q x)) parked) := by
    apply (hpark.pile 0 _).mono
    change base+(1+(q x).count+1) ≤ _
    dsimp only [K]; rw [Nat.add_mul] at bound
    simp only [Nat.add_mul]; omega
  have hdepth : 1 ≤ K*(S x+1) := Nat.mul_pos (by dsimp only [K];omega) (by omega)
  have run : BoundedFits env (bif decide (P x) then d else c) (pile 0 (q x) parked) (pile 0 (r x) parked)
      ((C+D)*(T x+1)) (base+K*(S x+1)) (K*(S x+1)) := by
    by_cases h : P x
    · simp only [h,decide_true,Bool.cond_true]
      apply (hd ⟨x,h⟩ env parked base hpark).mono <;>
        dsimp only [Function.comp_apply,K] <;> simp only [Nat.add_mul] <;> omega
    · simp only [h,decide_false,Bool.cond_false]
      apply (hc ⟨x,h⟩ env parked base hpark).mono <;>
        dsimp only [Function.comp_apply,K] <;> simp only [Nat.add_mul] <;> omega
  apply (BoundedFits.decodeBit run tagged hdepth).mono _ le_rfl le_rfl
  dsimp only [K]; simp only [Nat.add_mul]; omega

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile (effective_splitRoot)

/-- Code generation inserts two fixed bit-inspection instructions. -/
theorem choose_effective {Z : Type} [Primcodable Z] {a b : Z → Cmd} (ea : Effective ltr a)
    (eb : Effective ltr b) : Effective ltr (fun z => decodeBit (a z) (b z)) := by
  apply effective_splitRoot 0 (fun _ _ => .pass) _ (fun _ => effective_const _ _)
  apply effective_splitRoot 0 (fun z t => bif t then b z else a z) (fun _ => .pass)
  · intro t; cases t <;> assumption
  · exact effective_const _ _

theorem choose_within {N : ℕ} (hn : 0<N) {a b : Cmd} (ha : Within N a) (hb : Within N b) :
    Within N (decodeBit a b) := PhysicalWalshCompile.tied_within hn ha hb

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSelectorNamed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the native XOR selector across arities and reserve degrees -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh Space PhysicalWalshCompile
open PhysicalWalshCompileChild KernelEffectiveFamily CommonRegisters GeneratorSyntax Filter
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (wire)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (level)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (active)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (width)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (prefFigure)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (suffix)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (childBits)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch (unpack)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch (easy_unpack)

/-- Compile a test of the compact descriptor with both the descriptor and
the ordered lane preserved on the work tape. The test may use the literal
arity and second control parameter. -/
theorem compileTag (test : World → Bool) (hasTest : regime.Has test) :
    ∃ (emit : ℕ × ℕ → Cmd) (R e : ℕ),
    Effective ltr emit ∧ (∀ k, Within R (emit k)) ∧
    ∀ (a W D d : ℕ), e ≤ d →
      let v := fun t : XorInput W => allowance (a+1) d t.shape
      let packet := fun t : XorInput W =>
        Tree.fork (send (Header.wire (a+1) t.shape)) (send (laneFlat (a+1) W t.shape t.row))
      ClosedRuns (emit (a,D)) v v packet
        (fun t => .fork (.atom (test ⟨a,D,0,t.shape⟩)) (packet t)) := by
  let tested (t : World) := (test t,descriptor t)
  obtain ⟨N,e,hdr,he,hh,reg,body⟩ := configuredWith tested (hasTest.pair wire)
  obtain ⟨fin,hfin⟩ : ∃ c : Cmd, KernelEffectiveFamily.Runs c unpack := easy_unpack
  obtain ⟨R,hN,hr,hf⟩ := ((eventually_ge_atTop N).and
    ((eventually_gt_atTop 0).and (RegisterSelect.within_eventually fin))).exists
  let key (k : ℕ × ℕ) : Control := (k.1+1,k.2,0)
  have keyComp : Computable key := (Computable.succ.comp Computable.fst).pair
    (Computable.snd.pair (Computable.const 0))
  let build k := (PhysicalWalshCompile.left (hdr (key k))).join fin
  have effective : Effective ltr build := (KernelEffectiveFamily.effective_left (hh.comp keyComp)).join
    (effective_const ltr fin)
  refine ⟨build,R,e,effective,fun k => ⟨within_left hr (RegisterSelect.within_mono hN _ (reg _)),hf⟩,?_⟩
  intro a W D d ed
  let A := a+1
  let s (t : XorInput W) := t.shape
  let hd (t : XorInput W) := Header.wire A (s t)
  let row (t : XorInput W) := laneFlat A W (s t) t.row
  let u (t : XorInput W) : World := ⟨a,D,0,s t⟩
  let v (t : XorInput W) := allowance A d (s t)
  have pay {j : ℕ} (hj : j ≤ d) (t : XorInput W) : (Header.scale A (s t)+1)^j ≤ v t :=
    (Nat.pow_le_pow_right (by omega) hj).trans (Nat.le_add_left ..)
  have headerFits : Small v (send ∘ hd) := by
    refine ⟨1,fun t => ?_⟩
    have h := pay (he.trans ed) t
    change Header.scale A (s t) ≤ 1*(v t+1)
    rw [pow_one] at h
    omega
  have rowFits : Small v (send ∘ row) := by
    refine ⟨16,fun t => ?_⟩
    have h := SwapPrefix.stream_cost A W d (s t) _ t.row (SwapPrefix.length_le A W (s t))
    change size (row t) ≤ 16*v t+1 at h
    change size (row t) ≤ 16*(v t+1)
    omega
  obtain ⟨C,hC⟩ := body a D (0 : Fin (a+1))
  have check : Scan (hdr (key (a,D))) v (send ∘ hd) (fun t => send (tested (u t))) := by
    refine ⟨headerFits,C,fun t env park => ?_⟩
    exact ((hC (s t)).1 env park).mono (Nat.mul_le_mul_left C ((pay ed t).trans (Nat.le_succ _)))
  let z (t : XorInput W) := (tested (u t),row t)
  have first := check.park (send ∘ row) rowFits
  have out : Small v (send ∘ z) := first.output
  exact (first.seq (Scan.linear hfin z out)).closed

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontNamed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the live threshold branch around named front gates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Space PhysicalWalsh CommonRegisters GeneratorSyntax

/-- A single control program handles either a literal reserve or one computed
from the current shape. -/
theorem compileGateAt {Z : Type} [Primcodable Z] (a : Z → ℕ) (D : Z → Shape → ℕ)
    (tag : Z → Cmd) (K e : ℕ) (testCode : Effective ltr tag) (rt : ∀ z, Within K (tag z))
    (runTag : ∀ z, SelectorRuns (a z) (D z) e (tag z))
    (small large : Z → Cmd) (es : Effective ltr small) (el : Effective ltr large) (R : ℕ)
    (regS : ∀ z, Within R (small z)) (regL : ∀ z, Within R (large z)) :
    let emit := fun z => (tag z).join (decodeBit (small z) (large z))
    ∃ N : ℕ, Effective ltr emit ∧ 0 < N ∧ (∀ z, Within N (emit z)) ∧
      ∀ (z : Z) (W : ℕ) (ρ : ℝ) (arity : 4 ≤ a z) (d : ℕ), e ≤ d →
        let A := a z+1
        let g := Interior.axes (a z) arity
        branchRuns (W:=W) g (fun s => ¬ fitsReserve (a z) (D z s) s)
          (nodeScan (a z) W d (ElementarySweep.extra A)) (nodeArena (a z) W d) (small z) →
        branchRuns (W:=W) g (fun s => fitsReserve (a z) (D z s) s)
          (fun s => allowance A d s + Interior.extra (a z) W ρ s) (allowance A d) (large z) →
        PhysicalWalshCompileXorPacket.FlatRuns (W:=W)
          (nodeScan (a z) W d (branchClock (a z) W ρ (D z))) (nodeArena (a z) W d) g (emit z) := by
  intro cmd
  let N := max R K + 1
  have pN : 0 < N := Nat.succ_pos _
  have leR : R ≤ N := (le_max_left ..).trans (Nat.le_succ _)
  have leK : K ≤ N := (le_max_right ..).trans (Nat.le_succ _)
  refine ⟨N,testCode.join (choose_effective es el),pN,fun z =>
    ⟨RegisterSelect.within_mono leK _ (rt _),
      choose_within pN (RegisterSelect.within_mono leR _ (regS z)) (RegisterSelect.within_mono leR _ (regL z))⟩,?_⟩
  intro z W ρ arity d de
  dsimp only
  intro hs hl
  let A := a z+1
  let g := Interior.axes (a z) arity
  let P (x : XorInput W) := fitsReserve (a z) (D z x.shape) x.shape
  let T (x : XorInput W) := nodeScan (a z) W d (branchClock (a z) W ρ (D z)) x.shape
  let S (x : XorInput W) := nodeArena (a z) W d x.shape
  let q (x : XorInput W) := send (Header.wire A x.shape,laneFlat A W x.shape x.row)
  let r (x : XorInput W) := send (laneFlat A W x.shape (PhysicalWalshNode.xor (a z) g x.shape x.row))
  have srun : ClosedRuns (small z) (T ∘ Subtype.val) (S ∘ Subtype.val)
      (fun t : {x // ¬ P x} => q t.val) (r ∘ Subtype.val) := by
    apply hs.mono _ (fun _ => le_rfl)
    intro t
    have lo : ElementarySchedule.slotWidth A t.val.shape < XorThreshold.cutoff (D z t.val.shape) (Header.scale A t.val.shape) :=
      Nat.lt_of_not_ge t.property
    simp only [T,Function.comp_apply,nodeScan,branchClock,FrontClock.extra,ite_eq_left lo,A,le_refl]
  have lrun : ClosedRuns (large z) (T ∘ Subtype.val) (S ∘ Subtype.val)
      (fun t : {x // P x} => q t.val) (r ∘ Subtype.val) := by
    apply hl.mono _ (fun _ => le_max_left ..)
    intro t
    have hi : ¬ ElementarySchedule.slotWidth A t.val.shape < XorThreshold.cutoff (D z t.val.shape) (Header.scale A t.val.shape) :=
      Nat.not_lt.mpr t.property
    change allowance _ _ _ + Interior.extra _ _ _ _ ≤ nodeArena _ _ _ _ + FrontClock.extra A W ρ (D z t.val.shape) _
    rw [FrontClock.extra,ite_eq_right hi]
    exact Nat.add_le_add_right (le_max_left ..) _
  have tagRun : ClosedRuns (tag z) T S q (fun x => .fork (.atom (decide (P x))) (q x)) :=
    (runTag z W d de).mono (fun _ => (le_max_left ..).trans (Nat.le_add_right ..)) (fun _ => le_max_left ..)
  exact EffectiveBoundedTask.Runs.sequence tagRun (chooseNamed P srun lrun)


end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSquareSelector
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A Walsh front selector with a reserve computed from the current header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh Space PhysicalWalshCompile
open PhysicalWalshCompileChild CommonRegisters GeneratorSyntax
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (level)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (active)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (width)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (prefFigure)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (suffix)
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileChild (childBits)

/-- One emitted program per arity inspects each incoming node's compact header,
computes the live reserve degree and emits the branch bit, preserving the
descriptor and lane. The register and polynomial bounds apply across arities. -/
theorem compileSquareSelector : ∃ (emit : ℕ → Cmd) (R e : ℕ),
    Effective ltr emit ∧ (∀ a, Within R (emit a)) ∧
    ∀ (a W d : ℕ), e ≤ d →
      let v := fun t : XorInput W => allowance (a+1) d t.shape
      let packet := fun t : XorInput W =>
        Tree.fork (send (Header.wire (a+1) t.shape)) (send (laneFlat (a+1) W t.shape t.row))
      ClosedRuns (emit a) v v packet (fun t => .fork (.atom (decide
        (XorThreshold.cutoff (squareDegree (a+1) t.shape) (Header.scale (a+1) t.shape) ≤
          Interior.L (a+1) t.shape))) (packet t)) := by
  let test (t : World) := decide (XorThreshold.cutoff (squareDegree (t.a+1) t.shape)
    (Header.scale (t.a+1) t.shape) ≤ Interior.L (t.a+1) t.shape)
  have q := scaleFigureOf (fun t : World => t.a+1) World.shape level active width prefFigure suffix
  have hd := (q.added (Figure.natural 1)).short_log
  obtain ⟨emit,R,e,eff,reg,run⟩ := compileTag test (hasComparison hd q childBits)
  exact ⟨fun a => emit (a,0),R,e,eff.comp (Computable.id.pair (Computable.const 0)),
    fun _ => reg _,fun a W d he => run a W 0 d he⟩

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorNativeSquare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named large-field XOR gates at a degree-independent threshold -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode PhysicalWalsh.XorThreshold
open Controlled Interior GeneratorSyntax CommonRegisters

/-- The virtual cost width pays a fixed interpreter's reserve on every
square-log large field. No extra cells appear in the physical record array. -/
theorem squareNativeOfGate {ρ : ℝ} (upper : ρ ≤ 1) {D : ℕ} {c : Cmd} (gate : WorldGate ρ D c) :
    SquareNative ρ (XorWindow.duskCmd c) := by
  intro a W ha
  apply nativeOfGateOn gate a W (D^2) ha
  · intro s large
    apply XorSquare.reserve_le_extra
    have h := payload_le_suffix (A:=a+1) (D:=FrontDispatch.squareDegree (a+1) s)
      (Q:=Header.scale (a+1) s) (L:=L (a+1) s) (by omega) large
    simpa only [XorSquare.cut,FrontDispatch.squareDegree,payloadBits,pow_two,B,
      show a+1-4=a-3 by omega] using h
  · intro s large
    exact factor_le_prefix upper large (Nat.le_add_left ..)

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorGateTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.strip_payload _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Totality of the emitted XOR instruction forest

At a fixed descriptor the instruction list and the possible finite arrays
are finite. Their maximum resource consumption therefore gives a common
arena for the named forest interpreter even without a rate certificate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Adic Strip Staff Loom Packed Controlled Controlled.PositionProgram

/-- The very same program file used for the quantitative gate runs to
completion with arbitrary total opcodes. Bounds may depend on the descriptor. -/
theorem StagesTotal.gateTotal {X : Type} {r : Regime X} {P k : X → ℕ} (hk : Realizes r k)
    {U : X → Type} {u : (x:X) → Series (U x)} {cmd : Cmd} (h : StagesTotal r P k u cmd) :
    GateTotal r P k u (gateCmd r k hk cmd) := by
  classical
  obtain ⟨time,space,step⟩ := h
  let D := forestDegree r k hk
  let State (x:X) := Input (P x) (k x) (U x)
  let Job (x:X) := {q // q ∈ instructions (k x)} × State x
  let (x:X) : Fintype (U x) := Fintype.ofEquiv (Fin (u x).count) (u x).index.symm
  let (x:X) : Fintype (Block 2 (P x)) := Fintype.ofEquiv (Fin (2^P x)) (flatAddress 2 (P x)).symm
  let (x:X) : Fintype {q // q ∈ instructions (k x)} :=
    Fintype.subtype (instructions (k x)).toFinset (by simp)
  let size (x:X) (f:State x) := (store (u x) f).count
  let price (x:X) (j:Job x) := max (time ⟨x,j⟩) (space ⟨x,j⟩)
  let V (x:X) := max ((r.scale x+1)^D) (max (Finset.univ.sup (size x)) (Finset.univ.sup (price x)))
  have run (i : OpWorld P k U) : max (time i) (space i) ≤ V i.1 :=
    (Finset.le_sup (f:=price i.1) (Finset.mem_univ i.2)).trans ((le_max_right ..).trans (le_max_right ..))
  have box (x) (f:State x) : (store (u x) f).count ≤ 1*V x := by
    rw [one_mul]
    exact (Finset.le_sup (f:=size x) (Finset.mem_univ f)).trans ((le_max_left ..).trans (le_max_right ..))
  have forest := (XorForest.boundedProgramOnNamed k (fun x => guardWidth (k x))
    (instructionTable r k hk)).choose_spec id (fun x f => store (u x) f) V (fun _ => 0) 1
    (fun _ => by unfold guardWidth; omega) (fun _ => le_max_left ..) box
    (step.mono (fun i => (le_max_left ..).trans ((run i).trans (by simp))) (fun i => (le_max_right ..).trans (run i)))
  exact ⟨_,_,forest⟩

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorDuskTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Total execution of a specified Dusk XOR record command

The mathematical clock for a particular reached input can be enlarged to
cover both codecs, the gate call, and its return frame. None of these clocks
are values consumed by the generated physical source.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Strip Space EffectiveBoundedTask
open Controlled.PositionProgram XorSweep

noncomputable section

/-- Wrap exactly the same gate program that the cost-sensitive Dusk compiler
uses, from its uncharged execution on the selected inputs. -/
theorem duskOfTotalNamed {I : Type} (P L S w : I → ℕ) (hs : ∀ i, 0 < S i)
    (header : I → Tree) (x : (i : I) → ℕ → Dusk.Grain (w i)) {c : Cmd}
    (inner : ∃ time space : I → ℕ, EffectiveBoundedTask.Runs c time space
      (fun i => .fork (header i) (store (Series.natural (S i*(2*(w i+1)))) (duskRow (P:=P i) (L:=L i) (x i))))
      (fun i => store (Series.natural (S i*(2*(w i+1))))
        (duskRow (P:=P i) (L:=L i) (x i) ∘ directed (gate (L i))))) :
    DuskTotal P L S w header x (duskCmd c) := by
  obtain ⟨time,space,core⟩ := inner
  let io i := (2^(P i+3*L i)*S i+1)*(w i+1)
  let area i := max (io i) (space i)
  let full i := max (time i) (area i)
  exact ⟨full,area,duskOfGateNamed P L S w hs header full area (fun _ => le_max_right ..) x
    (fun _ => le_max_left ..) (core.mono (fun _ => le_max_left ..) (fun _ => le_max_right ..))⟩

/-- Select a reached descriptor and its actual payload from the gate's
unrestricted indexed correctness certificate. -/
theorem duskOfGateTotal {X Y : Type} (r : Regime X) (P L S w : X → ℕ) {c : Cmd}
    (core : GateTotal r P (fun x => 3*L x) (fun x => Series.natural (S x*(2*(w x+1)))) c)
    (select : Y → X) (hs : ∀ y, 0 < S (select y))
    (x : (y : Y) → ℕ → Dusk.Grain (w (select y))) :
    DuskTotal (P ∘ select) (L ∘ select) (S ∘ select) (w ∘ select) (r.header ∘ select) x (duskCmd c) := by
  obtain ⟨time,space,run⟩ := core
  let pick (y : Y) : (b : X) × Input (P b) (3*L b) (Fin (S b*(2*(w b+1)))) :=
    ⟨select y,duskRow (P := P (select y)) (L := L (select y)) (x y)⟩
  apply duskOfTotalNamed _ _ _ _ hs _ x
  refine ⟨time ∘ pick,space ∘ pick,?_⟩
  simpa only [pick,Function.comp_def,Nat.mul_div_cancel_left _ (by decide : 0 < 3)] using run.on pick

end
end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorNativeTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Total execution of the native Walsh core on every reached shape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Strip Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileSwapRulers (World)
open PhysicalWalshCompileInteriorHeader (nativeRegime)

/-- Reindex the terminating native gate to actual padded signed-record lanes.
Only the positive-level geometry is used. The finite-code source and physical
input and output encodings coincide with the cost-sensitive native pass. -/
theorem nativeTotalOfGate {gate : Cmd}
    (ok : XorWindow.GateTotal nativeRegime worldPrefix worldBits worldRow gate)
    (a W : ℕ) (ha : 4 ≤ a) (pred : Shape → Prop) :
    NativeTotalOn a W pred (XorWindow.duskCmd gate) := by
  let I := {t : XorInput W // pred t.shape}
  let s (i : I) := i.val.shape
  let pick (i : I) : World := ⟨a,W,0,0,0,s i⟩
  let stride (t : World) := S t.a t.shape
  let width (t : World) := t.shape.w
  let x (i : I) := extend (a+1) W (s i) i.val.row
  have positive (i : I) : 0 < stride (pick i) := Nat.mul_pos (s i).suff_pos (Nat.two_pow_pos _)
  have pass := XorWindow.duskOfGateTotal nativeRegime worldPrefix worldSlot stride width ok pick positive x
  obtain ⟨time,space,C,hc⟩ := pass
  refine ⟨time,space,C,fun i env park base room => ?_⟩
  have h := hc i env park base room
  change BoundedFits env _ (pile 0 (.fork (rawHeader a W (s i))
    (send (stream (rows a W (s i)*S a (s i)) (x i)))) park)
    (pile 0 (send (stream (rows a W (s i)*S a (s i)) (moved (a:=a) i.val))) park) _ _ _ at h
  rw [rows_mul_S (W:=W) ha i.val.positive] at h
  exact h

/-- A total physical address-stage file induces a total recursive front
gate independently of the outer tuple's exponent and reserve certificate. -/
theorem nativeTotalOfStage {stage : Cmd}
    (ok : XorWindow.StagesTotal nativeRegime worldPrefix worldBits worldRow stage)
    (a W : ℕ) (ha : 4 ≤ a) (pred : Shape → Prop) :
    NativeTotalOn a W pred (XorWindow.duskCmd (XorWindow.gateCmd nativeRegime worldBits nativeWidth stage)) :=
  nativeTotalOfGate (ok.gateTotal nativeWidth) a W ha pred

open Controlled.PositionProgram
open PhysicalWalshCompileInteriorHeader (nativeP)

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSquareJoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Total and rate-sensitive executions of the same selected Walsh gate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Space PhysicalWalsh GeneratorSyntax CommonRegisters

private theorem chooseTotal {I : Type} (P : I → Prop) [DecidablePred P] (q r : I → Tree)
    {tag c d : Cmd} {V : I → ℕ} (head : ClosedRuns tag V V q (fun i => .fork (.atom (decide (P i))) (q i)))
    (small : PhysicalWalshCompileInterior.Ends c (fun i : {x // ¬ P x} => q i.val) (r ∘ Subtype.val))
    (large : PhysicalWalshCompileInterior.Ends d (fun i : {x // P x} => q i.val) (r ∘ Subtype.val)) :
    PhysicalWalshCompileInterior.Ends (tag.join (decodeBit c d)) q r := by
  obtain ⟨st,ss,slow⟩ := small
  obtain ⟨lt,ls,fast⟩ := large
  let T i := V i + (if h : P i then lt ⟨i,h⟩ else st ⟨i,h⟩)
  let S i := V i + (if h : P i then ls ⟨i,h⟩ else ss ⟨i,h⟩)
  have left : ClosedRuns c (T ∘ Subtype.val) (S ∘ Subtype.val)
      (fun i : {x // ¬ P x} => q i.val) (r ∘ Subtype.val) :=
    slow.mono (fun x => by simpa only [T,Function.comp_apply,dite_eq_right x.property] using Nat.le_add_left (st x) (V x.val))
      (fun x => by simpa only [S,Function.comp_apply,dite_eq_right x.property] using Nat.le_add_left (ss x) (V x.val))
  have right : ClosedRuns d (T ∘ Subtype.val) (S ∘ Subtype.val)
      (fun i : {x // P x} => q i.val) (r ∘ Subtype.val) :=
    fast.mono (fun x => by simpa only [T,Function.comp_apply,dite_eq_left x.property] using Nat.le_add_left (lt x) (V x.val))
      (fun x => by simpa only [S,Function.comp_apply,dite_eq_left x.property] using Nat.le_add_left (ls x) (V x.val))
  exact ⟨T,S,EffectiveBoundedTask.Runs.sequence
    (head.mono (fun _ => Nat.le_add_right ..) (fun _ => Nat.le_add_right ..))
    (chooseNamed P left right)⟩

/-- The selector, lower gate and native gate are physically identical in the
two conclusions. A slow candidate can carry its own arbitrary execution
bound, while a good candidate obtains the square-log clock and node arena. -/
theorem compileSquareGateJoint {Z : Type} [Primcodable Z] (a : Z → ℕ) (ha : Computable a)
    (small large : Z → Cmd) (es : Effective ltr small) (el : Effective ltr large) (R : ℕ)
    (regS : ∀ z, Within R (small z)) (regL : ∀ z, Within R (large z)) :
    ∃ (emit : Z → Cmd) (N e : ℕ), Effective ltr emit ∧ 0<N ∧ (∀ z, Within N (emit z)) ∧
      (∀ (z : Z) (W : ℕ) (ρ : ℝ) (arity : 4 ≤ a z) (d : ℕ), e ≤ d →
        let A := a z+1
        let g := Interior.axes (a z) arity
        branchRuns (W:=W) g (fun s => ¬ squareFits (a z) s)
          (nodeScan (a z) W d (ElementarySweep.extra A)) (nodeArena (a z) W d) (small z) →
        branchRuns (W:=W) g (squareFits (a z))
          (fun s => allowance A d s + Interior.extra (a z) W ρ s) (allowance A d) (large z) →
        PhysicalWalshCompileXorPacket.FlatRuns (W:=W)
          (nodeScan (a z) W d (squareExtra (a z) W ρ)) (nodeArena (a z) W d) g (emit z)) ∧
      ∀ z W (arity : 4 ≤ a z), let g := Interior.axes (a z) arity
        branchTotal (W:=W) g (fun s => ¬ squareFits (a z) s) (small z) →
        branchTotal (W:=W) g (squareFits (a z)) (large z) → flatTotal (W:=W) g (emit z) := by
  obtain ⟨tag,K,e,et,rt,ht⟩ := compileSquareSelector
  obtain ⟨N,ee,hN,reg,run⟩ := compileGateAt a (fun z => squareDegree (a z+1)) (tag ∘ a) K e (et.comp ha)
    (fun z => rt _) (fun z W d => ht (a z) W d) small large es el R regS regL
  refine ⟨_,N,e,ee,hN,reg,run,?_⟩
  intro z W arity g sm lg
  exact chooseTotal (fun t : XorInput W => squareFits (a z) t.shape) _ _
    (ht (a z) W e le_rfl) sm lg

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSquareElementaryJoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The same front-gate command realizes slow and sharp executions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code PhysicalWalsh Space CommonRegisters GeneratorSyntax

/-- Emit a single program for the two canonical adjacent slots. Every reached
short branch terminates on the complete elementary sweep. The native branch
can supply data-dependent budgets even for a candidate lacking the sharp rate. -/
theorem compileSquareWithNativeJoint {Z : Type} [Primcodable Z] (a W : Z → ℕ)
    (ha : Computable a) (hw : Computable W) (large : Z → Cmd)
    (el : Effective ltr large) (R : ℕ) (regL : ∀ z, Within R (large z)) :
    ∃ (emit : Z → Cmd) (N e : ℕ), Effective ltr emit ∧ 0 < N ∧ (∀ z, Within N (emit z)) ∧
      (∀ (z : Z) (ρ : ℝ) (arity : 4 ≤ a z) (d : ℕ), e ≤ d →
        let A := a z+1
        let g := Interior.axes (a z) arity
        branchRuns (W:=W z) g (squareFits (a z))
          (fun s => allowance A d s + Interior.extra (a z) (W z) ρ s) (allowance A d) (large z) →
        PhysicalWalshCompileXorPacket.FlatRuns (W:=W z)
          (nodeScan (a z) (W z) d (squareExtra (a z) (W z) ρ)) (nodeArena (a z) (W z) d) g (emit z)) ∧
      ∀ (z : Z) (arity : 4 ≤ a z),
        let g := Interior.axes (a z) arity
        branchTotal (W:=W z) g (squareFits (a z)) (large z) →
        flatTotal (W:=W z) g (emit z) := by
  obtain ⟨Rs,es,walk,eff,reg,hwalk⟩ := PhysicalWalshCompileElementaryRelease.compiled false
  let key (z : Z) : PhysicalWalshCompileSwapRulers.Control := (a z+1,W z,1,2,0)
  have keyComp : Computable key :=
    (Computable.succ.comp ha).pair (hw.pair (Computable.const (1,2,0)))
  obtain ⟨emit,N,e,hgen,pos,hreg,branch,total⟩ :=
    compileSquareGateJoint a ha (walk ∘ key) large (eff.comp keyComp) el (max Rs R)
      (fun z => RegisterSelect.within_mono (le_max_left ..) _ (reg (key z)))
      (fun z => RegisterSelect.within_mono (le_max_right ..) _ (regL z))
  have short (z : Z) (arity : 4 ≤ a z) (d : ℕ) (de : es ≤ d) :
      PhysicalWalshCompileXorPacket.FlatRuns (W:=W z)
        (nodeScan (a z) (W z) d (ElementarySweep.extra (a z+1))) (nodeArena (a z) (W z) d)
        (Interior.axes (a z) arity) (walk (key z)) := by
    let g := Interior.axes (a z) arity
    have ne : g.2 ≠ g.1 := by intro h; have h' := congrArg Fin.val h; change 1=2 at h'; omega
    have elementary := hwalk (a z) (W z) g.2 g.1 ne 0 d de
    rw [PhysicalWalshCompileElementaryRelease.full_slice g.2 g.1 ne] at elementary
    exact elementary
  refine ⟨emit,N,max e es,hgen,pos,hreg,?_,?_⟩
  · intro z ρ arity d hd
    dsimp only
    intro native
    exact branch z (W z) ρ arity d ((le_max_left ..).trans hd)
      (PhysicalWalsh.ClosedRuns.on (short z arity d ((le_max_right ..).trans hd)) Subtype.val) native
  · intro z arity
    dsimp only
    intro largeTotal
    apply total z (W z) arity _ largeTotal
    exact ⟨_,_,PhysicalWalsh.ClosedRuns.on (short z arity es le_rfl) Subtype.val⟩

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSquareNativeJoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Termination and sharp bounds for a generated canonical XOR command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Space PhysicalWalsh GeneratorSyntax CommonRegisters
open KernelPass KernelPass.ComputableSyntax

/-- The selected raw descriptor determines arity and width. The single
generated command includes compact header expansion, native padding and
cropping, the square-log test and the full signed-record elementary branch.
The same command inherits termination and the sharp estimate from the native
program, each on precisely the headers that reach its branch. -/
theorem compileSquareFromNativeJoint {Z : Type} [Primcodable Z] (raw : Z → Raw) (hraw : Computable raw)
    (core : Z → Cmd) (hc : Effective ltr core) (R : ℕ) (reg : ∀ z, Within R (core z)) :
    ∃ (emit : Z → Cmd) (N e : ℕ), Effective ltr emit ∧ 0<N ∧ 1≤e ∧ (∀ z, Within N (emit z)) ∧
      (∀ (z : Z) (ρ : ℝ) (a W : ℕ) (ops : List Op) (arity : 4 ≤ a),
        raw z = (a+1,ops) → (Packed.decode (a+1) ops).i = W →
        PhysicalWalshCompileInterior.NativeOn a W ρ (squareFits a) (core z) →
        ∀ d, e ≤ d → PhysicalWalshCompileXorPacket.FlatRuns (W:=W)
          (nodeScan a W d (squareExtra a W ρ)) (nodeArena a W d) (Interior.axes a arity) (emit z)) ∧
      ∀ (z : Z) (a W : ℕ) (ops : List Op) (arity : 4 ≤ a),
        raw z = (a+1,ops) → (Packed.decode (a+1) ops).i = W →
        PhysicalWalshCompileInterior.NativeTotalOn a W (squareFits a) (core z) →
        flatTotal (W:=W) (Interior.axes a arity) (emit z) := by
  obtain ⟨large,M,f,el,pf,regL,native⟩ :=
    PhysicalWalshCompileInterior.compileOnTotal raw core hraw hc R reg
  let dims := PhysicalWalshCompile.Dispatch.dimensions ∘ raw
  have hdims : Computable dims := PhysicalWalshCompile.Dispatch.primrec_dimensions_q684.to_comp.comp hraw
  obtain ⟨emit,N,b,ee,pN,regE,gate,gateTotal⟩ :=
    compileSquareWithNativeJoint (fun z => (dims z).1) (fun z => (dims z).2)
      (Computable.fst.comp hdims) (Computable.snd.comp hdims) large el M regL
  have dimensions_eq (z : Z) (a W : ℕ) (ops : List Op) (shape : raw z = (a+1,ops))
      (width : (Packed.decode (a+1) ops).i = W) : (dims z).1 = a ∧ (dims z).2 = W := by
    refine ⟨by simp [dims,PhysicalWalshCompile.Dispatch.dimensions,shape],?_⟩
    change ((ComputableSyntax.Shape.algebra (raw z).1).parse (raw z).2).1.1 = W
    rw [shape,← Packed.decode_shape]
    exact width
  refine ⟨emit,N,max b f,ee,pN,pf.trans (le_max_right ..),regE,?_,?_⟩
  · intro z ρ a W ops arity shape width coreOK d de
    obtain ⟨ad,wd⟩ := dimensions_eq z a W ops shape width
    subst a
    subst W
    apply gate z ρ arity d ((le_max_left ..).trans de)
    have hf := (le_max_right ..).trans de
    have inner := (native z _ _ ops arity shape width _).1 ρ coreOK
    exact inner.mono (fun t => Nat.add_le_add_right (allowance_mono hf t.val.shape) _)
      (fun t => allowance_mono hf t.val.shape)
  · intro z a W ops arity shape width coreOK
    obtain ⟨ad,wd⟩ := dimensions_eq z a W ops shape width
    subst a
    subst W
    exact gateTotal z arity ((native z _ _ ops arity shape width _).2 coreOK)

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSquareStageJoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sharp and total execution of the same compiled front XOR -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Space PhysicalWalsh CommonRegisters GeneratorSyntax
open KernelPass KernelPass.ComputableSyntax PhysicalWalshCompileInterior

/-- Every total address stage gives a terminating front XOR on the real row.
For the same command, a stage with a certified exponent and reserve degree
also gives the sharp scan and arena bounds. -/
theorem compileSquareFromStageJoint_q684_oai {Z : Type} [Primcodable Z] (raw : Z → Raw) (hraw : Computable raw)
    (stage : Z → Cmd) (hs : Effective ltr stage) (R : ℕ) (reg : ∀ z, Within R (stage z)) :
    ∃ (emit : Z → Cmd) (N e : ℕ), Effective ltr emit ∧ 0 < N ∧ 1 ≤ e ∧ (∀ z, Within N (emit z)) ∧
      (∀ (z : Z) (ρ : ℝ) (a W : ℕ) (ops : List Op) (arity : 4 ≤ a),
        raw z = (a+1,ops) → (Packed.decode (a+1) ops).i = W → ρ ≤ 1 →
        (∃ D, XorWindow.StagesAt PhysicalWalshCompileInteriorHeader.nativeRegime
          worldPrefix worldBits worldRow ρ D (stage z)) →
        ∀ d, e ≤ d → PhysicalWalshCompileXorPacket.FlatRuns (W:=W)
          (nodeScan a W d (squareExtra a W ρ)) (nodeArena a W d) (Interior.axes a arity) (emit z)) ∧
      ∀ (z : Z) (a W : ℕ) (ops : List Op) (arity : 4 ≤ a),
        raw z = (a+1,ops) → (Packed.decode (a+1) ops).i = W →
        XorWindow.StagesTotal PhysicalWalshCompileInteriorHeader.nativeRegime
          worldPrefix worldBits worldRow (stage z) →
        flatTotal (W:=W) (Interior.axes a arity) (emit z) := by
  let r := PhysicalWalshCompileInteriorHeader.nativeRegime
  let gate z := XorWindow.gateCmd r worldBits nativeWidth (stage z)
  let core z := XorWindow.duskCmd (gate z)
  have eg : Effective ltr gate := XorWindow.gateCmd_effective r worldBits nativeWidth hs
  have ec : Effective ltr core := XorWindow.duskCmd_effective eg
  obtain ⟨G,_,hg⟩ := XorWindow.gateCmd_within r worldBits nativeWidth R
  obtain ⟨K,_,hk⟩ := XorWindow.duskCmd_within G
  obtain ⟨emit,N,e,ee,hn,he,within,run,total⟩ := compileSquareFromNativeJoint raw hraw core ec K
    (fun z => hk _ (hg _ (reg z)))
  refine ⟨emit,N,e,ee,hn,he,within,?_,?_⟩
  · intro z ρ a W ops arity key width upper certificate
    obtain ⟨D,hD⟩ := certificate
    have assembled : WorldGate ρ (max D forestReserve) (gate z) :=
      XorWindow.boundedGateOnNamed worldPrefix worldBits nativeWidth worldRow hD
    have native : SquareNative ρ (core z) := squareNativeOfGate upper assembled
    exact run z ρ a W ops arity key width (native a W arity)
  · intro z a W ops arity key width certified
    exact total z a W ops arity key width (nativeTotalOfStage certified a W arity (squareFits a))

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.compileSquareFromStageJoint_q684_oai := @OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.compileSquareFromStageJoint_q684_oai
