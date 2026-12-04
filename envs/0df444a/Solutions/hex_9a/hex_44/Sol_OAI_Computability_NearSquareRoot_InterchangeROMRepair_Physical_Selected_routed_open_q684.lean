-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.routed_open_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:54.285987+00:00
-- url     : https://prove2.me/submissions/cf26385b-b3b2-4e88-bd89-bdf294d3d3df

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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024
import Theorems.hex_21.hex_63.Thm_OAI_Computability_NearSquareRoot_Interchange_Template_Data_selected_state_uniform_q684
import Theorems.hex_b0.hex_64.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_Physical_Selected_selected_correction_leafStep_q684
import Theorems.hex_c1.hex_e2.Thm_OAI_Computability_NearSquareRoot_InterchangeROMRepair_SweepBank_command_priced_on_q684
import Theorems.hex_7e.hex_0e.Thm_OAI_Computability_NearSquareRoot_InterchangeROMStage_step_q684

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
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMajorant
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Freezing mixed-word routing prices at template generation time -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port InterchangeROMAddress
  InterchangeAffineMask KernelComputableAddress

/-- All input parameters, including the exponents and the opcode, may be
computed by the template generator. -/
theorem computable_perOp {X : Type} [Primcodable X] {M C K j b n : X → ℕ} {o : X → Opcode.Op}
    (hm : Computable M) (hc : Computable C) (hk : Computable K) (hj : Computable j)
    (hb : Computable b) (hn : Computable n) (ho : Computable o) :
    Computable fun x => perOp (M x) (C x) (K x) (j x) (b x) (n x) (o x) := by
  have tar := Computable.snd.comp (Computable.fst.comp (Computable.snd.comp ho))
  have src := Computable.snd.comp (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp ho)))
  have coeff := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp ho)))
  have top := Computable.fst.comp coeff
  have den := Computable.snd.comp coeff
  have pow : Computable₂ (fun x y : ℕ => x^y) := (primrec_pow Primrec.fst Primrec.snd).to_comp.to₂
  have add {f g : X → ℕ} (a : Computable f) (b : Computable g) : Computable (fun x => f x + g x) := Primrec.nat_add.to_comp.comp a b
  have mul {f g : X → ℕ} (a : Computable f) (b : Computable g) : Computable (fun x => f x * g x) := Primrec.nat_mul.to_comp.comp a b
  have q : Computable fun x => coeffWeight (o x) :=
    add (mul (.const 2) (add top den)) (.const 1)
  have r : Computable fun x => ranksWeight (b x) (n x) (o x) :=
    add (add (add (mul (.const 2) hb) (mul (.const 4) hn)) (mul (.const 2) (add tar src))) (.const 12)
  have lit : Computable fun x => literalWeight (b x) (n x) (o x) :=
    add (add (mul (.const 2) r) (mul (.const 20) (pow.comp q (.const 3)))) (.const 20)
  exact mul (add (add (mul (mul hm (add (pow.comp q (.const 2)) (.const 1))) (add hc (.const 1))) hk)
    (.const 1)) (pow.comp (add lit (.const 2)) hj)

theorem computable_perWord {X : Type} [Primcodable X] {M C K j b n : X → ℕ} {ops : X → Opcode.Word}
    (hm : Computable M) (hc : Computable C) (hk : Computable K) (hj : Computable j)
    (hb : Computable b) (hn : Computable n) (hw : Computable ops) :
    Computable fun x => perWord (M x) (C x) (K x) (j x) (b x) (n x) (ops x) := by
  let step (x : X) (p : Opcode.Op × ℕ) := perOp (M x) (C x) (K x) (j x) (b x) (n x) p.1 + p.2
  have hs : Computable₂ step := (Primrec.nat_add.to_comp.comp
    (computable_perOp (hm.comp .fst) (hc.comp .fst) (hk.comp .fst) (hj.comp .fst)
      (hb.comp .fst) (hn.comp .fst) (Computable.fst.comp .snd)) (Computable.snd.comp .snd)).to₂
  apply (GeneratorSyntax.computable_foldr hw (Computable.const 0) hs).of_eq
  intro x
  unfold perWord
  induction ops x with
  | nil => rfl
  | cons o tail ih => simp only [List.foldr_cons,List.map_cons,List.sum_cons,step,ih]

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMWordPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable coefficient for the whole address word

Each instruction has a frozen numerical weight. The header maintenance
performed by the sequence contributes one additional fixed cost per opcode.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.InterchangeBatch NearSquareRoot.InterchangeSpace

theorem primrec_weight : Primrec₂ weight :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst
    (Primrec.nat_mul.comp (Primrec.const 110) (Primrec.succ.comp Primrec.snd))) (Primrec.const 2)).to₂

theorem Step.mono {Q : Type} {job : Job Q} {cmd : Cmd} {h x y : Tree} {children : List Q}
    {t s d T S D : ℕ} (run : Step job cmd h x y children t s d)
    (ht : t ≤ T) (hs : s ≤ S) (hd : d ≤ D) : Step job cmd h x y children T S D := by
  intro parent env clock data ret ih r b hb
  exact (run parent env clock data ret ih r b hb).mono (by omega) (by omega) (by omega)

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressWordBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frozen numerical cost of an effective native movement word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMAddress InterchangeAddress InterchangeSpace

theorem computable_wordWeight {X : Type} [Primcodable X] {M C K j b n : X → ℕ} {ops : X → Opcode.Word}
    (hm : Computable M) (hc : Computable C) (hk : Computable K) (hj : Computable j)
    (hb : Computable b) (hn : Computable n) (ho : Computable ops) :
    Computable fun x => wordWeight (M x) (C x) (K x) (j x) (b x) (n x) (ops x) :=
  InterchangeROMSequence.primrec_weight.to_comp.comp
    (computable_perWord hm hc hk hj hb hn ho) (Primrec.list_length.to_comp.comp ho)

end OpcodeProgram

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

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable row-linear price for selected-field mask commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Mask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  IntegerMultiplication.Port InterchangeAddress InterchangeROMAddress Space

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Mask (request)
open _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Mask (request_layout)

theorem computable_linearPrice {X : Type} [Primcodable X] {b n : X → ℕ}
    (C D A : ℕ) (hb : Computable b) (hn : Computable n) :
    Computable fun x => linearPrice C D A (b x) (n x) := by
  have h : Computable fun x => 4*b x+8*n x+24 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) hb)
      (Primrec.nat_mul.to_comp.comp (Computable.const 8) hn)) (Computable.const 24)
  have hp (k : ℕ) : Computable fun x => (4*b x+8*n x+24)^k := by
    induction k with
    | zero => simpa using (Computable.const (α := X) 1)
    | succ k ih =>
      simpa only [pow_succ] using Primrec.nat_mul.to_comp.comp ih h
  exact Primrec.nat_mul.to_comp.comp (Computable.const C) (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (hp D) (Computable.const A)) (Computable.const 2))

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralRequest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The recursive request of a spectral coordinate pass

A view of the two chosen fields exposes the ordinary two-field input to the
recursive interchange. Its prefix, gap and suffix are computed from the parent
header, while the view preserves the byte order of the original row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralRequest

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom InterchangeAddress

variable {I J : Type} [DecidableEq J] {b n : ℕ}
    (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f : I → ℕ) (j : J)

/-- The child preserves the record count, width and payload bound. -/
theorem allowed_child (l : I → ℕ)
    (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) (i : I) :
    allowed f (countRows (b:=b) ord P G B f) l i (child ord P G B f j l v i) :=
  ⟨rfl,(axis ord P G B f j i).view.cost.symm,rfl⟩

end InterchangeSpectralRequest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomCostSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective resource coefficients for the packed literal-table instructions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code InterchangeROMTable

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (volumeFactor)

theorem primrec_alignedFactor {X : Type} [Primcodable X] {f o C : X → ℕ}
    (hf : Primrec f) (ho : Primrec o) (hc : Primrec C) :
    Primrec (fun x => alignedFactor (f x) (o x) (C x)) := by
  have plus {g : X → ℕ} (hg : Primrec g) (c : ℕ) : Primrec (fun x => g x + c) :=
    Primrec.nat_add.comp hg (Primrec.const c)
  have times {g : X → ℕ} (hg : Primrec g) (c : ℕ) : Primrec (fun x => c * g x) :=
    Primrec.nat_mul.comp (Primrec.const c) hg
  have hv : Primrec (fun x => volumeFactor (f x) (o x) (C x)) :=
    plus (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hf (plus hc 3))
      (Primrec.nat_mul.comp ho (plus hc 2))) hc) 12
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 3000) (times (plus hf 1) 401)) (times (plus ho 1) 250))
    (times ho 2)) (plus hv 1)

theorem primrec_packedFactor {X : Type} [Primcodable X] {f o C : X → ℕ}
    (hf : Primrec f) (ho : Primrec o) (hc : Primrec C) :
    Primrec (fun x => packedFactor (f x) (o x) (C x)) :=
  primrec_alignedFactor hf ho (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_alignedFactor hf ho hc) hc)
    (Primrec.const 2))

theorem primrec_wordClock : Primrec wordClock := by
  unfold wordClock
  exact Primrec.list_foldr Primrec.id (Primrec.const 1) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 50) (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))) (Primrec.const 1)))
    (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_romPayloadFactor {X : Type} [Primcodable X] {n m : X → ℕ} {bytes : X → SpellingTable}
    (hn : Primrec n) (hm : Primrec m) (hb : Primrec bytes) :
    Primrec (fun x => romPayloadFactor (n x) (m x) (bytes x)) :=
  primrec_packedFactor hn hm (Primrec.nat_mul.comp (Primrec.const 2) (primrec_wordClock.comp hb))

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageMoves
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked source indices and oriented chart slots in each sparse stage route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open Interchange Interchange.RectangleAtlas StageLedger StageRoute IntegerMultiplication.Port

variable {g : Frame} (r : Realization g)

theorem prepare_correct : r.CorrectRoute 0 (Sum.elim id Sigma.fst)
    (Sum.elim (fun _ => .idle) .prepare) := by
  rintro (v|e) <;> rfl

theorem align_correct : r.CorrectRoute 1 (Sum.map id Prod.snd)
    (Sum.elim (fun _ => .idle) (fun (j,e) => .align j e)) := by
  rintro (v|⟨j,e⟩) <;> rfl

theorem gather_correct : r.CorrectRoute 3
    (Sum.elim id (fun (j,t) => gatherFrom r.rect (r.sel true) j t))
    (Sum.elim (fun _ => .idle) (fun (j,t) => .gather j t)) := by
  rintro ((v|⟨j,b⟩)|⟨j,i,_|b⟩)
  · rfl
  · rfl
  · change (label (((minor g true)[i.val]?).getD 0),
      some (false,labelChart g false j.val (((minor g true)[i.val]?).getD 0))) = _
    rw [r.minor_get]; rfl
  · rfl

theorem distribute_correct : r.CorrectRoute 5
    (Sum.map id (fun (j,t) => (j,t.1)))
    (Sum.elim (fun _ => .idle) (fun (j,t) => .distribute j t)) := by
  rintro ((v|⟨j,b⟩)|⟨j,i,_|b⟩)
  · rfl
  · rfl
  · change (rankRow j.val i.val,
      some (true,labelChart g true j.val (((minor g false)[i.val]?).getD 0))) = _
    rw [r.minor_get]; rfl
  · rfl

theorem unalign_correct : r.CorrectRoute 7 (Sum.map id (fun (j,e) => (j,e.2.1)))
    (Sum.elim (fun _ => .idle) (fun (j,e) => .unalign j e)) := by
  rintro ((v|⟨j,i⟩)|⟨j,e⟩) <;> rfl

theorem restore_correct : r.CorrectRoute 9 id (Sum.elim (fun _ => .idle) .restore) := by
  rintro (v|e) <;> rfl

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical ordinal of every native rectangle register -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open IntegerMultiplication.Strip

variable {g : Frame} (r : Realization g)

theorem order_tab (n : ℕ) : (r.order n).tab (r.code n) = bank g n := by
  have h (i : Fin (bank g n).length) :
      r.code n ((r.indexEquiv n).symm i) = (bank g n).get i := by
    have eq := r.physRank_get n ((r.indexEquiv n).symm i)
    change (bank g n).get (r.indexEquiv n ((r.indexEquiv n).symm i)) = _ at eq
    rw [Equiv.apply_symm_apply] at eq
    exact eq.symm
  change ((List.finRange _).map (r.indexEquiv n).symm).map (r.code n) = _
  rw [List.map_map]
  exact (List.map_congr_left (fun i _ => h i)).trans (List.map_get_finRange _)

/-- This is the reindexing used for the route ledger; no zero-cost or unused slot
is introduced by the translation to ordinal row numbers. -/
theorem sum_bank {A : Type*} [AddCommMonoid A] (n : ℕ) [Fintype (r.Boundary n)] (price : Role → A) :
    ((bank g n).map price).sum = ∑ i, price (r.code n i) := by
  rw [← Fin.sum_univ_fun_getElem]
  symm
  apply Fintype.sum_equiv (r.indexEquiv n)
  intro i
  exact congrArg price (r.physRank_get n i).symm

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.states_initial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the packed ground components of an interchange stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

namespace Frame.Realization

variable {g : Frame} (r : Realization g) {n d : ℕ}
  {src : r.Boundary (n+1) → r.Boundary n} {mv : r.Boundary (n+1) → r.NativeMove}

private theorem route_map {A : Type} (f : ℕ × Frame.Move → A) :
    ((Frame.route g d n).map f) = blocks (Frame.bank g (n+1)) d (fun v j =>
      f ((Frame.bank g n).idxOf (Frame.leg g n v).1*d+j,(Frame.leg g n v).2)) := by
  simp [Frame.route,blocks,List.map_flatMap,List.map_map,Function.comp_def]

end Frame.Realization
end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTablePhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.states_initial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of the ground rectangle matrices on packed physical rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMStage InterchangeROMTable LoomRegisters Space

/-- A single label and a single lane supply the scaffold of every gate. -/
theorem gate_source_positive (f : Frame) (lanes : ℕ) (tag : Fin 5) (hl : 0 < f.labels)
    (hd : 0 < lanes) : 0 < (f.bank (inputBoundary tag)).length*lanes := by
  have h : InterchangeROMStage.label 0 ∈ f.labelsBank :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr hl,rfl⟩
  have h' : InterchangeROMStage.label 0 ∈ f.bank (inputBoundary tag) := by
    fin_cases tag <;> simp [inputBoundary,Frame.bank,h]
  exact Nat.mul_pos (List.length_pos_of_mem h') hd

end InterchangeROMStageTable

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMStageTable

theorem tape_eq_forest {f : Frame} (r : Realization f) (n lanes : ℕ)
    (x : r.Boundary n → Fin lanes → Tree) :
    r.Tape n lanes x = Task.forest id (((r.order n).explore.flatMap fun a =>
      (List.finRange lanes).map (Prod.mk a)).map fun z => x z.1 z.2) := rfl

end InterchangeROMStage.Frame.Realization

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
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankFields
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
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

variable {J A : Type} {D : A → Type}

theorem calls_length (s : Series A) (op : J → (a : A) → D a → D a)
    (js : List J) (x : (a : A) → D a) : (calls s op js x).length = js.length*s.count := by
  induction js generalizing x with
  | nil => simp [calls]
  | cons j js ih => simp [calls,ih,Nat.succ_mul,Nat.add_comm]

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralPacked
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral conversion of packed payloads

All payload positions of one outer address travel together in a single
two-field interchange request. The table acts at each payload position.
The local charge is the outer count times the payload width plus a single
polynomial in the descriptor size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralPacked

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom InterchangeAddress InterchangeSpectralRequest

variable {I J R : Type} [DecidableEq J] [CommRing R] {b n : ℕ}
    (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f : I → ℕ) {D : I → Type}
    (payload : (i : I) → Series (D i)) (digit : R → Tree)

private theorem inherits (l : I → ℕ) (j : J)
    (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) (i : I) :
    inherited b (P i) (G i) (B i) (child ord P G B f j l v i) := by
  intro k hk
  dsimp only [child] at hk
  simp only [preamble_false,silence_false_true,appendix_true,List.mem_append] at hk
  simp only [List.mem_append]
  rcases hk with (((hp | h₁) | h₂ | hg | h₃) | h₄ | hs)
  · exact .inr (.inl (.inl hp))
  · exact .inl (source_radix k _ b _ h₁)
  · exact .inl (source_radix k _ b _ h₂)
  · exact .inr (.inl (.inr hg))
  · exact .inl (source_radix k _ b _ h₃)
  · exact .inl (source_radix k _ b _ h₄)
  · exact .inr (.inr hs)

end InterchangeSpectralPacked

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPivot
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
open _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralPacked (inherits)

variable {I J : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ) (j : J)
  (v : (i : I) → domain (J:=J) (b:=b) P G B f i → Tree) (u : I)

theorem child_allowed :
    allowed f (countRows (b:=b) ord P G B f) l u (child ord P G B f l j v u) :=
  InterchangeSpectralRequest.allowed_child ord P G B f j l v u

theorem child_inherited : inherited b (P u) (G u) (B u) (child ord P G B f l j v u) :=
  inherits ord P G B f l j v u

end InterchangeROMRepair.Sweep

end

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
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem computable_factor {X : Type} [Primcodable X] {p half : X → ℕ} {inv : X → Bool}
    (hp : Computable p) (hh : Computable half) (hi : Computable inv) :
    Computable (fun x => factor (p x) (half x) (inv x)) :=
  ((primrec_romPayloadFactor (Primrec.const 3) (Primrec.const 1) Primrec.id).to_comp).comp
    (computable_spelled_table hp hh hi)

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem banks_count (l s : ℕ) : (banks l s).count = 2*(l*s) := by
  rw [banks,Series.count_cart,Series.count_natural]
  rfl

variable {p l s a m b f : ℕ} {P G S : Dims.Tape} {D : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)

theorem native_call_count (inv : Bool) (half : R) (x y : Bank R (Fin l) (X × D) (Fin s)) :
    (calls (banks l s) (fun j _ => update inv half j) (order a m inv) (streams x y)).length =
      2*l*s*m := by rw [calls_length,order_length,banks_count]; ac_rfl

end InterchangeROMRepair.SweepBank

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

theorem primrec_gate (hg : Primrec g) (tag n : ℕ) :
    Primrec fun x => gate (g x) tag n :=
  (Primrec.const tag).pair ((primrec_bank hg n).pair (primrec_bank hg (n+1)))

end InterchangeROMStage.Frame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageQuote
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.stageStates_initial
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

variable {j threshold : ℕ} {x : Template.Data}

theorem stage_minor_matrix (h : Valid j threshold x) :
    (fun i k : Fin x.rank => ((decode x.stageParameters).minor i k : x.Ground)) = x.middleMatrix := by
  funext i k
  change (((x.middle[(i.val * x.row.length)+k.val]?).getD 0 : ℕ) : x.Ground) = _
  rw [(minor_lengths h).1]
  rfl

theorem stage_base_matrix (x : Template.Data) :
    (fun i k : x.WideIndex => ((decode x.stageParameters).base i k : x.Ground)) = x.spec.base := by
  rfl

theorem stage_query_matrix (x : Template.Data) (q : Fin x.m) :
    (fun i k : x.WideIndex => ((decode x.stageParameters).query q i k : x.Ground)) = x.spec.term q := by
  funext i k
  dsimp only [decode,stageParameters]
  rw [List.getElem?_eq_getElem (by simp)]
  simp only [List.getElem_map,List.getElem_range,Option.getD_some]
  rfl

end Interchange.Template.Data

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
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computed local costs of selected native movement words -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeROMStage InterchangeAddress GeneratorSyntax

theorem computable_moveWeightMax (M C K e : ℕ) : Computable (moveWeightMax M C K e) := by
  let cost (x : Data) := OpcodeProgram.wordWeight M C K e x.b (x.a+x.m+x.a)
  have len : Primrec (fun x : Data => x.a+x.m+x.a) := Primrec.nat_add.comp
    (Primrec.nat_add.comp (primrec_header 3) (primrec_header 2)) (primrec_header 3)
  have hc : Computable₂ cost := (OpcodeProgram.computable_wordWeight (Computable.const _) (Computable.const _)
    (Computable.const _) (Computable.const _) ((primrec_header 1).to_comp.comp Computable.fst)
    (len.to_comp.comp Computable.fst) Computable.snd).to₂
  let rev (w : Opcode.Word) := w.reverse.map rewindOp
  have hr : Primrec rev := Primrec.list_map Primrec.list_reverse (primrec_rewindOp.comp Primrec.snd).to₂
  let combine (x : Data) (v : Opcode.Word × ℕ) := cost x v.1 + cost x (rev v.1) + v.2
  have hs : Computable₂ combine := (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (hc.comp Computable.fst (Computable.fst.comp Computable.snd))
      (hc.comp Computable.fst (hr.to_comp.comp (Computable.fst.comp Computable.snd))))
    (Computable.snd.comp Computable.snd)).to₂
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.const 1)
    (hc.comp Computable.id (Computable.const []))) (computable_foldr primrec_chart.to_comp (Computable.const 0) hs)

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intermediate semantic banks of the eleven-stage rectangle script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage.Frame.Realization
open Interchange StageRoute StageScript InterchangeROMStageTable InterchangeROMRepair

variable {g : Frame} (r : Realization g) {X : Type}

theorem correctRoute_at (k : Fin 6) : r.CorrectRoute (routePos k) (r.srcAt k) (r.moveAt k) := by
  fin_cases k
  · exact r.prepare_correct
  · exact r.align_correct
  · exact r.gather_correct
  · exact r.distribute_correct
  · exact r.unalign_correct
  · exact r.restore_correct

variable (p lanes : ℕ) [Fact p.Prime]
  (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ)

variable (π : r.NativeMove → Equiv.Perm X) (data : Fin g.labels → X → Fin lanes → ZMod p)

/-- At exit this trajectory is precisely the grouped mathematical stage. -/
theorem states_final :
    r.states p lanes minor base query π data 11 =
      eval π (stage r.rect (r.sel true) (r.sel false)
        (fun i k : Fin r.rank => (minor i k : ZMod p))
        (mixerMap (fun i k : Fin lanes => (base i k : ZMod p)))
        (fun q : Fin g.queries => mixerMap (fun i k : Fin lanes => (query q i k : ZMod p)))) data := rfl

end InterchangeROMStage.Frame.Realization

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifySelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Twelve boundary states of the selected native pencil -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data

open InterchangeROMStage InterchangeROMStageTable InterchangeROMRepair InterchangeSpectralFibre
  StageScript IntegerMultiplication.Strip.Dims

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}
  [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

/-- The compiled finite role trajectory ends at the exact predictor stage used
for the four invocations in the checked repair schedule. -/
theorem stageStates_stagePayload (h : Valid j threshold x) (v : x.Wide P G S f D) :
    stageStates h v 11 = stagePayload h v := by
  refine ((roleRealization h).states_final _ (Raw.rowCount x.m)
    (decode x.stageParameters).minor (decode x.stageParameters).base (decode x.stageParameters).query
    (withPayload D (nativeLayout h P G S f)).perm v).trans ?_
  change eval _ (StageRoute.stage x.rect (rowSel h) (colSel h)
    (fun i k : Fin x.rank => ((decode x.stageParameters).minor i k : x.Ground))
    (mixerMap (fun i k : x.WideIndex => ((decode x.stageParameters).base i k : x.Ground)))
    (fun q : Fin x.m => mixerMap (fun i k : x.WideIndex => ((decode x.stageParameters).query q i k : x.Ground))))
      v = _
  rw [stage_minor_matrix h,stage_base_matrix x]
  simp_rw [stage_query_matrix x]
  rfl

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordUniform
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One computable movement coefficient for every scalar row of a chosen stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStage InterchangeROMTable Space

theorem computable_rowFactor (M C K e : ℕ) : Computable (rowFactor M C K e) := by
  have hp : Computable fun x : Data => x.modulusIndex+1 :=
    (Primrec.succ.comp (Primrec.nat_sub.comp (primrec_header 0) (.const 1))).to_comp
  exact Primrec.nat_mul.to_comp.comp (computable_moveWeightMax M C K e)
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 2) (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (.const 2) hp) (.const 2))) (.const 1))

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageExecute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical execution of the numbered sparse movement banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM CommonRegisters Space

variable {g : Frame} (r : Realization g)

private theorem rangeMap {A : Type} (d : ℕ) (f : ℕ → A) :
    (List.finRange d).map (fun i => f i.val) = (List.range d).map f := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem cells_map {A : Type} (n d : ℕ) (x : Role → ℕ → A) :
    (r.cells n d).map (fun z => x (r.code n z.1) z.2.val) = blocks (bank g n) d x := by
  rw [← r.order_tab n]
  simp only [Series.tab,blocks,cells,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro i _
  exact rangeMap _ _

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable command quotation for the five numbered rectangle tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable
open InterchangeROMStage GeneratorSyntax

variable {X : Type} [Primcodable X]

theorem primrec_bytes : Primrec₂ bytes := by
  have hp : Primrec (fun z : Parameters × Frame.Table => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hd : Primrec (fun z : Parameters × Frame.Table => z.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hin : Primrec (fun z : Parameters × Frame.Table => (expandRoles z.2.2.1 z.1.2.2.1).length) :=
    Primrec.list_length.comp (primrec_expandRoles.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hd)
  exact InterchangeROMTable.primrec_spelled_matrixTable hp hin primrec_gateMatrix

theorem primrec_factor : Primrec fun z : Parameters × Frame.Table =>
    LoomRegisters.romPayloadFactor (z.2.2.1.length*z.1.2.2.1) (z.2.2.2.length*z.1.2.2.1) (bytes z.1 z.2) := by
  have hd : Primrec (fun z : Parameters × Frame.Table => z.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  apply LoomRegisters.primrec_romPayloadFactor _ _ primrec_bytes
  · exact Primrec.nat_mul.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) hd
  · exact Primrec.nat_mul.comp (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hd

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The recursive request list of a literal Hamming stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  IntegerMultiplication.Strip Space InterchangeSpace InterchangeROMSequence

variable {g : Frame} (r : Realization g) (d : ℕ) {Q : Type}

theorem mem_ledger {qs : (k : Fin 6) → r.Field d k → List Q} {q : Q} :
    q ∈ r.ledger d qs ↔ ∃ k z, q ∈ qs k z := by
  constructor
  · intro h
    obtain ⟨k,_,hw⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hw
    exact ⟨k,z,hz⟩
  · rintro ⟨k,z,hz⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨z,List.mem_flatMap.mpr ⟨z.1,(r.order _).complete _,List.mem_map.mpr
        ⟨z.2,List.mem_finRange _,rfl⟩⟩,hz⟩⟩

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolumeCoefficient
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable bounds over the finite rectangle stage

One coefficient bounds the number of ground slots at each bank boundary.
Another bounds the physical table factor at each of the five local matrix gates. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume

open InterchangeROMStage InterchangeROMStageTable LoomRegisters

private theorem primrec_finite_sum {X T : Type} [Primcodable X] (s : Finset T) (f : T → X → ℕ)
    (hf : ∀ t ∈ s, Primrec (f t)) : Primrec fun x => ∑ t ∈ s, f t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Primrec.const (α:=X) 0)
  | @insert a s ha ih =>
    have run := Primrec.nat_add.comp (hf a (Finset.mem_insert_self ..))
      (ih fun t ht => hf t (Finset.mem_insert_of_mem ht))
    simpa only [Finset.sum_insert ha] using run

theorem primrec_slots (n : ℕ) : Primrec fun c : Parameters => slots c n :=
  Primrec.nat_mul.comp (Primrec.list_length.comp (Frame.primrec_bank Primrec.fst n))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))

set_option maxHeartbeats 1600000 in
theorem primrec_gateFactor (tag : Fin 5) : Primrec fun c : Parameters => gateFactor c tag := by
  let args (c : Parameters) := (c,c.1.gate tag (inputBoundary tag))
  have ht : Primrec fun c : Parameters => c.1.gate tag (inputBoundary tag) :=
    Frame.primrec_gate Primrec.fst tag (inputBoundary tag)
  have pair : Primrec args := Primrec.id.pair ht
  let cost (z : Parameters × Frame.Table) := romPayloadFactor (z.2.2.1.length*z.1.2.2.1)
    (z.2.2.2.length*z.1.2.2.1) (bytes z.1 z.2)
  have hc : Primrec cost := primrec_factor
  exact (Primrec.comp (f:=cost) (g:=args) hc pair).of_eq (fun _ => rfl)

theorem primrec_slotMax : Primrec slotMax :=
  Primrec.succ.comp (primrec_finite_sum Finset.univ (fun n : Fin 12 => fun c => slots c n)
    (fun n _ => primrec_slots n))

theorem primrec_gateMax : Primrec gateMax :=
  Primrec.succ.comp (primrec_finite_sum Finset.univ (fun tag : Fin 5 => fun c => gateFactor c tag)
    (fun tag _ => primrec_gateFactor tag))

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVolumeBounds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective local time and space allowances for the entire grouped stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageVolume
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStage InterchangeROMStageTable

theorem primrec_packetFactor : Primrec packetFactor := by
  have p : Primrec (fun c : Parameters => c.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp primrec_slotMax
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) p) (Primrec.const 2))) (Primrec.const 4)

theorem primrec_localFactor : Primrec localFactor := by
  have route := Primrec.nat_mul.comp (Primrec.nat_add.comp primrec_slotMax (Primrec.const 2)) (Primrec.const 160)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.nat_add.comp route (Primrec.const 172)) primrec_packetFactor) primrec_gateMax) (Primrec.const 95)

theorem primrec_stageFactor : Primrec stageFactor :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 11) primrec_localFactor) (Primrec.const 23)

end InterchangeROMStageVolume

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The exact open-recursion contract of the generated rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  Space InterchangeSpace Frame.Realization InterchangeROMStageVolume InterchangeROMStageTable
  InterchangeROMSequence

variable {Q A Y : Type} (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime]
  (addr : Series A) (payload : Series Y) (π : r.NativeMove → Equiv.Perm (A × Y))
  (data : Fin (Frame.labels c.1) → A × Y → Fin c.2.2.1 → ZMod c.2.1)

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMStageVolume (primrec_finite_sum)

theorem primrec_fieldCount : Primrec₂ fieldCount := by
  apply primrec_finite_sum Finset.univ
  intro k _
  exact Primrec.nat_mul.comp (Primrec.list_length.comp (Frame.primrec_bank Primrec.fst (routePos k+1)))
    Primrec.snd

end InterchangeROMStage

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectFactor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable stage costs at ordinary and enlarged record widths -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMStage InterchangeROMStageVolume InterchangeROMRepair

theorem computable_chartFactor (M C K e : ℕ) : Computable (chartFactor M C K e) := by
  have count := primrec_fieldCount.comp primrec_roleFrame (Raw.primrec_rowCount.comp (primrec_header 2))
  have factors := Primrec.nat_add.comp (primrec_stageFactor.comp primrec_stageParameters)
    (primrec_localFactor.comp primrec_stageParameters)
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp factors.to_comp
    (Primrec.nat_mul.to_comp.comp ((Primrec.succ.comp count).to_comp)
      (Primrec.nat_mul.to_comp.comp (.const 4) (computable_rowFactor M C K e)))) (.const 1)

/-- The three actual charges in the selected stage are covered at once. -/
theorem chart_bounds (M C K e : ℕ) (x : Data) {m U B : ℕ}
    (hm : m ≤ B) (hU : U ≤ 4*B) (hB : 1 ≤ B) :
    let F := rowFactor M C K e x * U
    let bound := chartFactor M C K e x * B
    stageFactor x.stageParameters*m + fieldCount x.roleFrame (Raw.rowCount x.m)*F ≤ bound ∧
    localFactor x.stageParameters*m + F ≤ bound ∧ localFactor x.stageParameters*m + F+1 ≤ bound := by
  let s := stageFactor x.stageParameters
  let t := localFactor x.stageParameters
  let n := fieldCount x.roleFrame (Raw.rowCount x.m)
  let r := rowFactor M C K e x
  have hs := Nat.mul_le_mul_left s hm
  have ht := Nat.mul_le_mul_left t hm
  have hr : r*U ≤ 4*r*B := by
    calc r*U ≤ r*(4*B) := Nat.mul_le_mul_left _ hU
         _ = _ := by ring
  have hn := Nat.mul_le_mul_left n hr
  have eqn : chartFactor M C K e x*B = s*B + t*B + n*(4*r*B) + 4*r*B + B := by
    change (s+t+(n+1)*(4*r)+1)*B = _
    ring
  dsimp only
  change s*m+n*(r*U) ≤ _ ∧ t*m+r*U ≤ _ ∧ t*m+r*U+1 ≤ _
  rw [eqn]
  omega

private theorem chart_mass_of (e : ℕ) (hdr : InterchangeROMAddress.Header) (N pay width : ℕ)
    (hN : 0 < N) (hpay : pay ≤ width) (hpower : pay+1+(size hdr+1)^e ≤ 2*(width+1)) :
    let m := mass (send hdr) N pay
    let U := rowMass e hdr N pay
    let B := mass (send hdr) N width
    m ≤ B ∧ U ≤ 4*B ∧ 1 ≤ B := by
  have amount := Nat.mul_le_mul_left N (Nat.add_le_add_right hpay 1)
  have hu : rowMass e hdr N pay ≤ 4*(N*(width+1)) := by
    calc (N+1)*(pay+1+(size hdr+1)^e) ≤ (2*N)*(2*(width+1)) :=
          Nat.mul_le_mul (by omega) hpower
         _ = _ := by ring
  unfold InterchangeROMStageVolume.mass
  dsimp only
  omega

/-- A sufficiently wide record pays the same costs at its original width. -/
theorem chart_mass_thick (e : ℕ) (hdr : InterchangeROMAddress.Header) (N pay width : ℕ)
    (hN : 0 < N) (hpay : pay ≤ width) (hpow : (size hdr+1)^e ≤ width+1) :
    let m := mass (send hdr) N pay
    let U := rowMass e hdr N pay
    let B := mass (send hdr) N width
    m ≤ B ∧ U ≤ 4*B ∧ 1 ≤ B :=
  chart_mass_of e hdr N pay width hN hpay (by omega)

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectActive
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Positive active width for each gate of a verified rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open InterchangeROMRepair InterchangeROMStageTable

theorem stage_active {j threshold : ℕ} {x : Data} (h : Valid j threshold x) (tag : Fin 5) :
    0 < (x.roleFrame.bank (inputBoundary tag)).length * Raw.rowCount x.m := by
  apply gate_source_positive
  · exact h.1.2.2.2.2.2.2.1
  · unfold Raw.rowCount Sizes.rows Sizes.basisCount Sizes.pencilOrder
    positivity

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.states_initial _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common serialized bank at the two ends of a grouped stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {g : Frame} (r : Realization g)

private theorem natural_label_order (s : Series (Fin g.labels))
    (h : s.tab (labelCode (g := g)) = labelsBank g) : s.explore = List.finRange g.labels := by
  apply List.map_injective_iff.mpr (label_codec (g:=g)).injective
  change s.tab labelCode = _
  rw [h]
  change (List.range g.labels).map label = (List.finRange g.labels).map (fun v => label v.val)
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem start_label_order :
    ((r.order 0).explore : List (Fin g.labels)) = List.finRange g.labels :=
  natural_label_order (r.order 0) (r.order_tab 0)

theorem end_label_order :
    ((r.order 11).explore : List (Fin g.labels)) = List.finRange g.labels :=
  natural_label_order (r.order 11) (r.order_tab 11)

private theorem grouped_labels {l n : ℕ} {Z : Type} (f : Fin l → Fin n → Z) :
    (((List.finRange l).flatMap fun a => (List.finRange n).map (Prod.mk a))).map
        (fun z => f z.1 z.2) =
      List.ofFn fun i : Fin (l*n) => f i.divNat i.modNat := by
  have div {a : Fin l} {b : Fin n} (h : a.val*n+b.val < l*n) :
      (⟨_,h⟩ : Fin (l*n)).divNat = a := by
    apply Fin.ext
    change (a.val*n+b.val)/n = a.val
    rw [Nat.mul_comm a.val n,Nat.mul_add_div (by omega : 0<n),Nat.div_eq_of_lt b.isLt,Nat.add_zero]
  have rem {a : Fin l} {b : Fin n} (h : a.val*n+b.val < l*n) :
      (⟨_,h⟩ : Fin (l*n)).modNat = b := by
    apply Fin.ext
    change (a.val*n+b.val)%n = b.val
    simp [Nat.mod_eq_of_lt b.isLt]
  rw [List.ofFn_mul]
  rw [List.map_flatMap]
  simp only [div,rem,List.ofFn_eq_map,List.map_map,List.flatMap_def,Function.comp_def]

open NearSquareRoot.InterchangeROMRepair NearSquareRoot.InterchangeROMTable

variable {A Y : Type} {P : A → Type} {p n : ℕ} (rows : Series A) (pay : (a : A) → Series (P a))
    (key : (a : A) → P a → Y) (x : Physical.Bank (ZMod (p+1)) (Fin g.labels) Y (Fin n))

/-- The input packet of the native stage has exactly the label-major bank serialization. -/
theorem start_tape_bank :
    r.Tape 0 n (fun v i => stripe rows fun a => stripe (pay a) fun j => numeral (x v (key a j) i).val) =
      Task.forest id (Physical.LocalTable.Lift.bank rows pay key x) := by
  rw [tape_eq_forest]
  rw [start_label_order]
  apply congrArg (Task.forest id)
  exact grouped_labels (fun (v : Fin g.labels) (i : Fin n) =>
    stripe rows fun a => stripe (pay a) fun j => numeral (x v (key a j) i).val)

/-- The final stage writes back the same serialized row order. -/
theorem end_tape_bank :
    r.Tape 11 n (fun v i => stripe rows fun a => stripe (pay a) fun j => numeral (x v (key a j) i).val) =
      Task.forest id (Physical.LocalTable.Lift.bank rows pay key x) := by
  rw [tape_eq_forest]
  rw [end_label_order]
  apply congrArg (Task.forest id)
  exact grouped_labels (fun (v : Fin g.labels) (i : Fin n) =>
    stripe rows fun a => stripe (pay a) fun j => numeral (x v (key a j) i).val)

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selected grouped-stage packets in the repair leaf ABI -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMTable InterchangeROMRepair
  InterchangeROMRepair.Physical InterchangeROMStage Space InterchangeROM

variable {j threshold f : ℕ} {x : Template.Data} {P G S : Dims.Tape} {D : Type}
  [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

theorem stateTape_initial (h : Valid j threshold x) (rows : Series (x.Address P G S f))
    (pay : Series D) (v : x.Wide P G S f D) :
    stateTape h rows pay v 0 = Task.forest id (SweepBank.packed rows pay v) :=
  (roleRealization h).start_tape_bank rows (fun _ => pay) (fun a d => (a,d)) v

theorem stateTape_final (h : Valid j threshold x) (rows : Series (x.Address P G S f))
    (pay : Series D) (v : x.Wide P G S f D) :
    stateTape h rows pay v 11 = Task.forest id (SweepBank.packed rows pay (stagePayload h v)) := by
  unfold stateTape
  rw [stageStates_stagePayload h]
  exact (roleRealization h).end_tape_bank rows (fun _ => pay) (fun a d => (a,d)) (stagePayload h v)

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Price of the actual six sparse movement banks in the generated script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage

open InterchangeROM Interchange.StageScript Interchange.StageRoute

variable {T : Type}

private theorem flat_charges {A K : Type} (l : List A) (d : ℕ) (rank : A → ℕ) (op : A → K)
    (quote : K → ℕ) :
    ((l.flatMap (fun a => (List.range d).map fun k => (rank a+k,op a))).map (fun e => quote e.2)).sum =
      d*(l.map (fun a => quote (op a))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,
      Nat.mul_add,List.map_map,Function.comp_def]
    rw [show (List.range d).map (fun _ => quote (op a)) = List.replicate d (quote (op a)) from by simp]
    simp

namespace Frame.Realization

variable {f : Frame} (r : Realization f)

theorem route_charge (price : Frame.Move → ℕ) (d n : ℕ)
    {src : r.Boundary (n+1) → r.Boundary n} {op : r.Boundary (n+1) → r.NativeMove}
    [Fintype (r.Boundary (n+1))] (h : r.CorrectRoute n src op) :
    charge (T:=T) price (.inr (Frame.route f d n)) = d*∑ a, price (r.operand (op a)) := by
  change (((Frame.bank f (n+1)).flatMap (fun a => (List.range d).map fun k =>
      ((Frame.bank f n).idxOf (Frame.leg f n a).1*d+k, (Frame.leg f n a).2))).map
        (fun z => price z.2)).sum = _
  rw [flat_charges,r.sum_bank]
  apply congrArg (d * ·)
  apply Finset.sum_congr rfl
  intro k _
  rw [h k]

theorem script_charge {K E : Type} [_root_.Field K] [AddCommGroup E] [Module K E]
    (price : Frame.Move → ℕ) (d : ℕ) (M : Matrix (Fin r.rank) (Fin r.rank) K)
    (base : E →+ E) (term : Fin f.queries → E →+ E) :
    scriptCharge price (Frame.script f d) =
      d * cost (fun op => price (r.operand op)) (stage r.rect (r.sel true) (r.sel false) M base term) := by
  let : Fintype (r.Boundary (0+1)) := by change Fintype (r.Boundary 1); unfold Boundary; infer_instance
  let : Fintype (r.Boundary (1+1)) := by change Fintype (r.Boundary 2); unfold Boundary; infer_instance
  let : Fintype (r.Boundary (3+1)) := by change Fintype (r.Boundary 4); unfold Boundary; infer_instance
  let : Fintype (r.Boundary (5+1)) := by change Fintype (r.Boundary 6); unfold Boundary; infer_instance
  let : Fintype (r.Boundary (7+1)) := by change Fintype (r.Boundary 8); unfold Boundary; infer_instance
  let : Fintype (r.Boundary (9+1)) := by change Fintype (r.Boundary 10); unfold Boundary; infer_instance
  have a := r.route_charge (T:=Frame.Table) price d 0 r.prepare_correct
  have b := r.route_charge (T:=Frame.Table) price d 1 r.align_correct
  have c := r.route_charge (T:=Frame.Table) price d 3 r.gather_correct
  have e := r.route_charge (T:=Frame.Table) price d 5 r.distribute_correct
  have h := r.route_charge (T:=Frame.Table) price d 7 r.unalign_correct
  have j := r.route_charge (T:=Frame.Table) price d 9 r.restore_correct
  simp only [charge] at a b c e h j
  simp only [scriptCharge,Frame.script,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    a,b,c,e,h,j,charge,stage,partials,mix,scatter,collect,cost_seq,cost_route,cost_table,
    Nat.add_zero,Nat.zero_add,Nat.mul_add]
  simp only [Nat.add_assoc]
  rfl

end Frame.Realization

end InterchangeROMStage

namespace Interchange.Template.Data
open InterchangeROMStage InterchangeROMRepair

variable {j threshold : ℕ} {x : Data}

theorem literalStageCharge_eq (h : Valid j threshold x) [Fact (x.modulusIndex+1).Prime] :
    literalStageCharge x = Raw.rowCount x.m * StageScript.cost (wordPrice h) (predictorStage h) := by
  exact (roleRealization h).script_charge (fun op => Opcode.price (lookup x.chart op)) _
    x.middleMatrix (mixerMap x.spec.base) (fun q => mixerMap (x.spec.term q))

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding the emitted native requests by the literal stage price -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication.Code InterchangeROM

variable {g : Frame} (r : Realization g)

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization (route_map)

theorem charge_cells (d : ℕ) (price : Frame.Move → ℕ) (k : Fin 6) :
    charge (T:=Frame.Table) price (.inr (g.route d (routePos k))) =
      ((r.cells (routePos k + 1) d).map (fun z => price (r.operand (r.moveAt k z.1)))).sum := by
  change ((g.route d (routePos k)).map (fun e => price e.2)).sum = _
  rw [route_map]
  have h := r.cells_map (routePos k+1) d (fun v _ => price (g.leg (routePos k) v).2)
  refine ((congrArg List.sum h).symm).trans (congrArg List.sum (List.map_congr_left ?_))
  intro z _
  exact congrArg (fun q : Role × Frame.Move => price q.2) (r.correctRoute_at k z.1)

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The exact recursive docket of all native words in one selected stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication.Code InterchangeROM

private theorem flat_length {A Q : Type} (l : List A) (q : A → List Q) (price : A → ℕ)
    (h : ∀ a, (q a).length = price a) :
    (l.flatMap q).length = (l.map price).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,h,ih]

theorem ledger_length_eq_scriptCharge {g : Frame} (r : Realization g) {Q : Type} (d : ℕ)
    (qs : (k : Fin 6) → r.Field d k → List Q) (price : Frame.Move → ℕ)
    (h : ∀ k z, (qs k z).length = price (r.operand (r.moveAt k z.1))) :
    (r.ledger d qs).length = scriptCharge price (g.script d) := by
  let t (k : Fin 6) := charge (T:=Frame.Table) price (.inr (g.route d (routePos k)))
  have each (k : Fin 6) : ((r.cells (routePos k+1) d).flatMap (qs k)).length = t k := by
    unfold t
    rw [r.charge_cells]
    exact flat_length _ _ _ (h k)
  apply (flat_length (List.finRange 6) _ t each).trans
  rw [show List.finRange 6 = [0,1,2,3,4,5] from by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,t,scriptCharge,Frame.script,
    routePos,charge,Nat.add_zero,Nat.zero_add]

end InterchangeROMStage.Frame.Realization

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStage InterchangeROMRepair Space

theorem ledger_eq_literal {j threshold : ℕ} {x : Data} (h : Valid j threshold x) {Q : Type}
    (qs : (k : Fin 6) → (roleRealization h).Field (Raw.rowCount x.m) k → List Q)
    (hq : ∀ k z, (qs k z).length = wordPrice h ((roleRealization h).moveAt k z.1)) :
    ((roleRealization h).ledger (Raw.rowCount x.m) qs).length = x.literalStageCharge :=
  (roleRealization h).ledger_length_eq_scriptCharge _ qs (fun op => Opcode.price (lookup x.chart op)) hq

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Open recursion for the grouped predictor on the selected repair banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStage InterchangeROMStageVolume InterchangeROMSequence
  InterchangeROMRepair InterchangeROMRepair.Physical InterchangeROMTable
  InterchangeSpectralFibre Space

/-- Every recursive request here is an actual entry of the concatenated six-pass
ledger. Its price is bounded by the selected chart, with no ceiling per scalar lane. -/
theorem selected_stage_step : ∃ M C K e : ℕ, 1 ≤ e ∧ ∀ {j threshold f l : ℕ}
    {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
    (h : Valid j threshold x) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S)
    {D : Type} (pay : Series D) (v : x.Wide P G S f D),
    let hdr := InterchangeROMAddress.header f P G S
    let rows := x.stageRows P G S f
    let F := rowFactor M C K e x * rowMass e hdr rows.count pay.count
    let m := mass (send hdr) rows.count pay.count
    ∃ qs, qs.length = x.literalStageCharge ∧
      (∀ q∈qs, OpcodeProgram.Valid (b:=x.b) f rows.count l P G S (x.recordGood pay) q) ∧
      Step (Request.job x.b) (Selected.stage x) (send hdr)
        (Task.forest id (SweepBank.packed rows pay v))
        (InterchangeROM.packet (send hdr) (SweepBank.packed rows pay (stagePayload h v))) qs
        (stageFactor x.stageParameters*m+fieldCount x.roleFrame (Raw.rowCount x.m)*F)
        (localFactor x.stageParameters*m+F) (localFactor x.stageParameters*m+F+1) := by
  obtain ⟨M,C,K,e,he,H⟩ := selected_state_uniform_q684
  refine ⟨M,C,K,e,he,?_⟩
  intro j threshold f l x nz hp h P G S hP hG hS D pay v
  let r := roleRealization h
  let N := Raw.rowCount x.m
  let hdr := InterchangeROMAddress.header f P G S
  let rows := x.stageRows P G S f
  let F := rowFactor M C K e x * rowMass e hdr rows.count pay.count
  let law := fun (k : Fin 6) (z : r.Field N k) =>
    H (l:=l) h P G S hP hG hS pay v k z.1 z.2
  choose qs len valid moves using law
  refine ⟨r.ledger N qs,ledger_eq_literal h qs len,?_,?_⟩
  · intro q hq
    obtain ⟨k,z,hz⟩ := (r.mem_ledger _).mp hq
    exact valid k z q hz
  · let pi : r.NativeMove → Equiv.Perm (x.Address P G S f × D) := (withPayload D (nativeLayout h P G S f)).perm
    let : Fact x.stageParameters.2.1.Prime := hp
    have stage := InterchangeROMStage.step_q684 x.stageParameters r rows pay pi v
      (Request.job x.b) x.chart x.wordCmd (send hdr) qs F F F (stage_active h)
      (fun k z d => moves k (z,d))
    change Step _ (Selected.stage x) _ (stateTape h rows pay v 0)
      (.fork (send hdr) (stateTape h rows pay v 11)) _ _ _ _ at stage
    rw [stateTape_initial,stateTape_final] at stage
    exact stage

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected chart on a complete native repair bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStageVolume InterchangeROMSequence
  Interchange.Template Space InterchangeROM

theorem layout_nonempty {x : Data} [NeZero x.b] {f : ℕ} {P G S : Tape}
    (hP : solid P) (hG : solid G) (hS : solid S) (hb : 2 ≤ x.b) :
    0 < (x.stageRows P G S f).count := by
  let pin (L : Tape) (ok : solid L) : Pin L :=
    (Dims.layout L).follow ⟨0,by simpa only [Dims.space] using Dims.wide L ok⟩
  have fields (t : ℕ) : solid (Adic.field x.b t) := by
    induction t with
    | zero => simp [Adic.field,solid]
    | succ t ih => exact (solid_cons ..).mpr ⟨hb,ih⟩
  let digit := pin (Adic.field x.b f) (fields f)
  let a : x.Address P G S f := (pin P hP, fun _ => digit, pin G hG, fun _ => digit, pin S hS)
  exact Nat.zero_lt_of_lt ((x.stageRows P G S f).index a).isLt

/-- A single computable chart coefficient works both for already thick records
and for the enlarged local mass at arbitrary widths. -/
theorem chart_step : ∃ e : ℕ, 1 ≤ e ∧ ∃ K : Data → ℕ, Computable K ∧
    ∀ {j threshold f width localWidth : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
      (h : Data.Valid j threshold x) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S)
      {D : Type} (pay : Series D) (_ : pay.count ≤ localWidth)
      (_ : (size (InterchangeROMAddress.header f P G S)+1)^e ≤ localWidth+1) (z : x.Wide P G S f D),
      let H := send (InterchangeROMAddress.header f P G S)
      ChartStep h P G S pay width (K x * mass H (x.stageRows P G S f).count localWidth) z := by
  obtain ⟨M,C,K,e,he,run⟩ := Data.selected_stage_step
  refine ⟨e,he,Data.chartFactor M C K e,Data.computable_chartFactor M C K e,?_⟩
  intro j threshold f width localWidth x nz prime h P G S p g s D pay hw hpow z
  let hdr := InterchangeROMAddress.header f P G S
  let N := (x.stageRows P G S f).count
  obtain ⟨qs,ln,valid,stage⟩ := run (l:=width) h P G S p g s pay z
  have hn : 0<N := layout_nonempty p g s (Data.radix_gt_one h)
  obtain ⟨hm,hU,hB⟩ := Data.chart_mass_thick e hdr N pay.count localWidth hn hw hpow
  obtain ⟨ht,hs,hd⟩ := Data.chart_bounds M C K e x hm hU hB
  exact ⟨qs,ln,valid,stage.mono ht hs hd⟩

/-- Unconditional version. Polynomial header overhead is charged solely in
the local mass. The child width in every transmitted request stays unchanged. -/
theorem chart_step_enlarged : ∃ e : ℕ, 1 ≤ e ∧ ∃ K : Data → ℕ, Computable K ∧
    ∀ {j threshold f width : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
      (h : Data.Valid j threshold x) (P G S : Tape) (_ : solid P) (_ : solid G) (_ : solid S)
      {D : Type} (pay : Series D) (_ : pay.count ≤ width) (z : x.Wide P G S f D),
      let hdr := InterchangeROMAddress.header f P G S
      let localWidth := width+(size hdr+1)^e
      ChartStep h P G S pay width (K x * mass (send hdr) (x.stageRows P G S f).count localWidth) z := by
  obtain ⟨e,he,K,hK,run⟩ := chart_step
  refine ⟨e,he,K,hK,?_⟩
  intro j threshold f width x nz prime h P G S p g s D pay hw z
  exact run (width:=width) (localWidth:=width+_) h P G S p g s pay (by omega) (by omega) z

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedLeafStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Leaf-wise open execution on a selected native repair bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeAddress Interchange.Template InterchangeROM

theorem LeafStep.mono {j threshold f w A B : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
    {h : Data.Valid j threshold x} {P G S : Tape} {D : Type} {pay : Series D}
    {a : Leaf} {u v : List Tree} (s : LeafStep h P G S f pay w A a u v) (b : A ≤ B) :
    LeafStep h P G S f pay w B a u v := by
  obtain ⟨qs,len,valid,run⟩ := s
  exact ⟨qs,len,valid,run.mono b b b⟩

theorem ChartStep.toLeaf {j threshold f w B : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
    {h : Data.Valid j threshold x} {P G S : Tape} {D : Type} {pay : Series D} {z : x.Wide P G S f D}
    (step : ChartStep h P G S pay w B z) :
    LeafStep h P G S f pay w B .stage (wideBank x P G S f pay z) (wideBank x P G S f pay (Data.stagePayload h z)) := by
  obtain ⟨qs,len,valid,run⟩ := step
  refine ⟨qs,?_,valid,run⟩
  rw [len,Data.literalStageCharge_eq h]
  exact le_rfl

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The recursive-call ledger of the compiled auxiliary sweeps -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch LoomRegisters
open Physical (Positions Allowance Bank)

variable {J A : Type} {D : A → Type}

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "F" => Fin (a+m+a)

theorem emitted_length (w : ℕ) (pay : Series E) (half : ℕ) (inv : Bool)
    (x y : Bank R (Fin l) (X × E) (Fin s)) : (emitted w pay half inv x y).length = 2*l*s*m :=
  by simp only [emitted,List.length_map,native_call_count]

theorem emitted_typed (w : ℕ) (pay : Series E) (half : ℕ) (inv : Bool) (x y : Bank R (Fin l) (X × E) (Fin s))
    (q : Request b) (hq : q ∈ emitted w pay half inv x y) :
    (allowed (fun _ : Unit => f) (fun _ => (layout P G S a m b f).count) (fun _ => w) () q ∧
     ∀ k, InterchangePayloadBank.Good (fun _ : Unit => pay) (fun z : R => InterchangeROMTable.numeral z.val) ()
       (q.contents k)) ∧ inherited b P G S q := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨⟨Sweep.child_allowed ..,fun k => ⟨_,rfl⟩⟩,Sweep.child_inherited (Equiv.refl F) (fun _ : Unit => P) (fun _ => G) (fun _ => S)
    (fun _ => f) (fun _ => w) z.1 _ ()⟩

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective scan factors for an entire packed spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax LoomRegisters InterchangeBatch
open InterchangeROMRepair.Physical (Allowance)

theorem computable_scanRate {X : Type} [Primcodable X] {p half : X → ℕ} {inv : X → Bool}
    (hp : Computable p) (hh : Computable half) (hi : Computable inv) :
    Computable (fun x => scanRate (p x) (half x) (inv x)) :=
  Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const _)
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hp)
      (Computable.const 11))) (SweepTable.computable_factor hp hh hi)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepPriceHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable row support for the mask, pivot and saved headers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  InterchangeROMAddress InterchangeAddress

theorem computable_headerPrice {X : Type} [Primcodable X] {b n : X → ℕ}
    (hb : Computable b) (hn : Computable n) :
    Computable fun x => headerPrice (b x) (n x) :=
  Primrec.nat_add.to_comp.comp (Computable.const maskK)
    (Physical.Mask.computable_linearPrice coeff deg factor hb hn)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepLinear
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Template-computable linear time and peak space for a compiled spectral sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)

theorem computable_rate {X : Type} [Primcodable X] {b n p half : X → ℕ} {inv : X → Bool}
    (hb : Computable b) (hn : Computable n) (hp : Computable p) (hh : Computable half) (hi : Computable inv) :
    Computable (fun x => rate (b x) (n x) (p x) (half x) (inv x)) :=
  Primrec.nat_add.to_comp.comp (computable_headerPrice hb hn) (computable_scanRate hp hh hi)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable time and space coefficients for both compiled check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch
open Physical (Positions Allowance Bank sweep directions)
open InterchangeSpectralFibre (lift)

theorem computable_price {T : Type} [Primcodable T] {a m l s b p half : T → ℕ} {inv : T → Bool}
    (ha : Computable a) (hm : Computable m) (hl : Computable l) (hs : Computable s)
    (hb : Computable b) (hp : Computable p) (hh : Computable half) (hi : Computable inv) :
    Computable fun t => price (a t) (m t) (l t) (s t) (b t) (p t) (half t) (inv t) := by
  let add {f g : T → ℕ} := fun (hf : Computable f) (hg : Computable g) => Primrec.nat_add.to_comp.comp hf hg
  let mul {f g : T → ℕ} := fun (hf : Computable f) (hg : Computable g) => Primrec.nat_mul.to_comp.comp hf hg
  have n := mul (Computable.const 2) (mul hl hs)
  have j := add (add ha hm) ha
  have k := Sweep.computable_rate hb j hp hh hi
  have v := add (add (Sweep.computable_headerPrice hb j) (mul n (add (mul (Computable.const 2) hp)
    (Computable.const 12)))) (Computable.const 3)
  exact (add (Computable.const 1) (mul hm (add (add (mul (add n (Computable.const 2))
    (mul (Computable.const 160) v)) (mul n k)) (Computable.const 2)))).pair (add (mul (Computable.const 172) v) k)

end InterchangeROMRepair.SweepBank

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedSweepPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive charges and uniform time/space for the two selected sweep leaves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
set_option maxRecDepth 2600
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress InterchangeROM
  Interchange.Template InterchangeSpectralFibre

theorem computable_sweepFactor : Computable sweepFactor := by
  have h (inv : Bool) : Computable (fun x : Data => sweepPrice x inv) :=
    SweepBank.computable_price (Data.primrec_header 3).to_comp (Data.primrec_header 2).to_comp
      (Data.primrec_header 4).to_comp ((Raw.primrec_checkCount.comp (Data.primrec_header 2)).to_comp)
      (Data.primrec_header 1).to_comp Data.primrec_modulusIndex.to_comp
      ((Raw.primrec_halfCode.comp Data.primrec_modulusIndex).to_comp) (Computable.const inv)
  have bound (k : Bool) := Primrec.nat_max.to_comp.comp (Computable.fst.comp (h k)) (Computable.snd.comp (h k))
  exact Primrec.nat_max.to_comp.comp (bound false) (bound true)

private theorem sweepPrice_le (x : Data) (inv : Bool) :
    (sweepPrice x inv).1 ≤ sweepFactor x ∧ (sweepPrice x inv).2 ≤ sweepFactor x := by
  unfold sweepFactor
  cases inv <;> omega

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedSweepOpen
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Open execution on precisely the requests emitted by each native sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  Space InterchangeROMAddress InterchangeAddress InterchangeROM InterchangeSpace
  Interchange.Template InterchangeSpectralFibre

open _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected (sweepPrice_le)

private theorem peak_map {T : Type} (p : T → ℕ) (qs : List T) :
    (qs.map p).foldr max 0 = childPeak p qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons,List.foldr_cons,childPeak,ih]

variable {j threshold w f : ℕ} {x : Data} [Fact (x.modulusIndex+1).Prime] [NeZero x.b]
    {P G S : Tape} {D : Type}

local notation "H" => send (InterchangeROMAddress.header f P G S)
local notation "L" => SweepBank.layout P G S x.a x.m x.b f

omit [NeZero x.b] in
theorem sweep_step (h : Data.Valid j threshold x) (ok : ∀ k ∈ P++G++S, 2 ≤ k ∧ k ≤ x.b)
    (pay : Series D) (hw : pay.count ≤ w) (inv : Bool) (u v : x.Short P G S f D) :
    let qs := SweepBank.emitted w pay (half x) inv u v
    let M := InterchangeROMStageVolume.mass H (L).count w
    let out := sweep (lift (directions inv x.half))
    InterchangeROMSequence.Step (Request.job x.b) (sweepLeaf x inv) H
      (Task.forest id (shortBank x P G S f pay u ++ shortBank x P G S f pay v))
      (packet H (shortBank x P G S f pay (out u) ++ shortBank x P G S f pay (out v))) qs
      (sweepFactor x*M) (sweepFactor x*M) (sweepFactor x*M) := by
  intro qs M out parent env price data depth solves r base hr
  let C := (L).count*(w+1)+1
  let child (q : Request x.b) : Allowance := ⟨price q,data q,depth q⟩
  have hm : 0 < x.m := lt_of_lt_of_le (by decide : 0 < 2) h.1.2.2.2.2.2.1
  have cm : C ≤ M := by dsimp [C,M,InterchangeROMStageVolume.mass]; omega
  have kt := Nat.mul_le_mul (sweepPrice_le x inv).1 cm
  have ks := Nat.mul_le_mul (sweepPrice_le x inv).2 cm
  have run := SweepBank.command_priced_on_q684 hm h.1.2.2.1.two_le ok pay hw parent env child
    (half x) inv u v solves r base hr
  change BoundedFits _ _ _ _
    ((sweepPrice x inv).1*C+(qs.map price).sum) (base+((sweepPrice x inv).2*C+(qs.map data).foldr max 0))
    ((sweepPrice x inv).2*C+(qs.map depth).foldr max 0) at run
  rw [peak_map,peak_map] at run
  exact run.mono (Nat.add_le_add_right kt _) (by omega) (Nat.add_le_add_right ks _)

/-- Both directions satisfy the selected phase bound with their ordered, typed
dockets and arbitrary individual child prices. -/
theorem sweep_leaves (h : Data.Valid j threshold x) (ok : ∀ k ∈ P++G++S, 2 ≤ k ∧ k ≤ x.b)
    (pay : Series D) (hw : pay.count ≤ w) (inv : Bool) (u v : x.Short P G S f D) :
    let M := InterchangeROMStageVolume.mass H (L).count w
    let out := sweep (lift (directions inv x.half))
    LeafStep h P G S f pay w (sweepFactor x*M) (if inv then .backward else .forward)
      (shortBank x P G S f pay u ++ shortBank x P G S f pay v)
      (shortBank x P G S f pay (out u) ++ shortBank x P G S f pay (out v)) := by
  intro M out
  refine ⟨SweepBank.emitted w pay (half x) inv u v,?_,?_,?_⟩
  · rw [SweepBank.emitted_length]
    cases inv <;> simp [phaseCalls,price,Nat.mul_assoc]
  · intro q hq
    have z := SweepBank.emitted_typed w pay (half x) inv u v q hq
    exact ⟨z.1.1,z.1.2,z.2⟩
  · cases inv <;> exact sweep_step h ok pay hw _ u v

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedOpenCases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four routed leaves of the selected Hermite program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeAddress Interchange.Template
  InterchangeROMStageVolume

/-- Every routed native transition carries its own recorded child list and
a local charge with one computable template coefficient. Only the local
allowance uses the polynomially enlarged width. -/
theorem routed_open_q684_oai : ∃ e : ℕ, 1 ≤ e ∧ ∃ K : Data → ℕ, Computable K ∧
    ∀ {j threshold f w : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
      (h : Data.Valid j threshold x) {P G S : Tape} (_ : ∀ k∈P++G++S, 2≤k ∧ k≤x.b)
      {D : Type} (pay : Series D) (_ : pay.count ≤ w) (a : Leaf) (src dst : List Tree)
      (_ : LocalTable.Lift.Routed a) (_ : transfer h P G S f pay a src dst),
      let hdr := InterchangeROMAddress.header f P G S
      let width := w+(size hdr+1)^e
      let M := mass (send hdr) (x.stageRows P G S f).count width
      LeafStep h P G S f pay w (K x*M) a src dst := by
  obtain ⟨e,he,chart,hchart,runChart⟩ := chart_step_enlarged
  obtain ⟨correct,hcorrect,runCorrect⟩ := selected_correction_leafStep_q684
  let K := fun x : Data => max (chart x) (max (sweepFactor x) (correct x))
  have hK : Computable K := Primrec.nat_max.to_comp.comp hchart
    (Primrec.nat_max.to_comp.comp computable_sweepFactor hcorrect)
  refine ⟨e,he,K,hK,?_⟩
  intro j threshold f w x nz prime h P G S ok D pay hw a src dst route tr
  let hdr := InterchangeROMAddress.header f P G S
  let W := w+(size hdr+1)^e
  let N := (x.stageRows P G S f).count
  let M := mass (send hdr) N W
  have hM : mass (send hdr) N w ≤ M := by
    have := Nat.mul_le_mul_left N (show w+1 ≤ W+1 by dsimp [W]; omega)
    dsimp only [M,InterchangeROMStageVolume.mass]
    omega
  have hc : chart x*M ≤ K x*M := Nat.mul_le_mul_right M (le_max_left ..)
  have hs : sweepFactor x*mass (send hdr) N w ≤ K x*M :=
    Nat.mul_le_mul ((le_max_left ..).trans (le_max_right ..)) hM
  have ht : correct x*mass (send hdr) N w ≤ K x*M :=
    Nat.mul_le_mul ((le_max_right ..).trans (le_max_right ..)) hM
  have hp : solid P := fun k hk => (ok k (by simp [hk])).1
  have hg : solid G := fun k hk => (ok k (by simp [hk])).1
  have hb : solid S := fun k hk => (ok k (by simp [hk])).1
  cases tr with
  | stage z => exact (runChart h P G S hp hg hb pay hw z).toLeaf.mono hc
  | forward y z => exact (sweep_leaves h ok pay hw false y z).mono hs
  | backward y z => exact (sweep_leaves h ok pay hw true y z).mono hs
  | correct y z => exact (runCorrect x h P G S ok f pay w hw y z).mono ht
  | duplicate | extract | restore | copyCube | finish => exact False.elim route

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.routed_open_q684_oai := @OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.routed_open_q684_oai
