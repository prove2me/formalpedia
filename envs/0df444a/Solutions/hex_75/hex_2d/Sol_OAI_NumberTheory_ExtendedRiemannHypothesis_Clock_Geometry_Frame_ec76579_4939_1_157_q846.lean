-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_157_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:29:57.780581+00:00
-- url     : https://prove2.me/submissions/422cf479-f162-4d46-98e8-3d18845a83eb

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_84.hex_53.Def_OAIQ846ER012
import Definitions.hex_52.hex_af.Def_OAIQ846ER017
import Definitions.hex_74.hex_16.Def_OAIQ846ER026

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

private theorem ec76579_1706_1_105 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12260) ec76579_1706_1_71

private theorem ec76579_1706_1_106 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12260) ec76579_1706_1_71

private theorem ec76579_1706_1_107 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_71) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12260) ec76579_1706_1_71 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12260) ec76579_1706_1_71

private theorem ec76579_1706_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_71), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 s ec76579_1706_1_71 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12260) ec76579_1706_1_71

private theorem ec76579_1706_1_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) ec76579_1706_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12260) ec76579_1706_1_71

private theorem ec76579_1706_1_187 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

private theorem ec76579_1706_1_320 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec76579_1706_1_252) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec76579_1706_1_39)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76579_1706_1_252 ec76579_1706_1_39 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec76579_1706_1_327 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_71 d) :=
  ec76579_1706_1_124 ec76579_1706_1_311

private theorem ec76579_1706_1_328 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308

private theorem ec76579_1706_1_329 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308 ec76579_1706_1_61 ec76579_1706_1_308 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308

private theorem ec76579_1706_1_330 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_71 d) :=
  ec76579_1706_1_105 ec76579_1706_1_311

private theorem ec76579_1706_1_331 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311 d t :=
  ec76579_1706_1_106 ec76579_1706_1_311

private theorem ec76579_1706_1_332 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_61 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308

private theorem ec76579_1706_1_342 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311 ec76579_1706_1_71 ec76579_1706_1_311 :=
  ec76579_1706_1_119 ec76579_1706_1_311

private theorem ec76579_1706_1_343 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308

private theorem ec76579_1706_1_345 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_336 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_336 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76579_1706_1_336

private theorem ec76579_1706_1_346 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76579_1706_1_341

private theorem ec76579_1706_1_347 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_336 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76579_1706_1_336

private theorem ec76579_1706_1_348 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76579_1706_1_336

private theorem ec76579_1706_1_387 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 ec76579_1706_1_100 ec76579_1706_1_352 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352

private theorem ec76579_1706_1_391 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352

private theorem ec76579_1706_1_394 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15332) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_100 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352

private theorem ec76579_1706_1_396 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15332) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15332) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15332) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352

private theorem ec76579_1706_1_400 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_390 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_390 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76579_1706_1_390

private theorem ec76579_1706_1_403 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_390 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_390 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_390 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76579_1706_1_390

private theorem ec76579_1706_1_404 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76579_1706_1_390

private theorem ec76579_1706_1_405 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_390 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76579_1706_1_390

private theorem ec76579_1706_1_408 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_390 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_390 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_390 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76579_1706_1_390

private theorem ec76579_1706_1_411 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363

private theorem ec76579_1706_1_414 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_68 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363

private theorem ec76579_1706_1_416 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363

private theorem ec76579_1706_1_417 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363 ec76579_1706_1_68 ec76579_1706_1_363 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363

private theorem ec76579_1706_1_424 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_419 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_419 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76579_1706_1_419

private theorem ec76579_1706_1_427 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76579_1706_1_419

private theorem ec76579_1706_1_429 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_419 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76579_1706_1_419

private theorem ec76579_1706_1_431 :
    @LE.le Real Real.instLE ec76579_1706_1_252 ec76579_1706_1_39 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec76579_1706_1_252 ec76579_1706_1_39 ec76579_1706_1_320

private theorem ec76579_1706_1_443 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_434 d t :=
  ec76579_1706_1_106 ec76579_1706_1_434

private theorem ec76579_1706_1_445 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_434 ec76579_1706_1_71 ec76579_1706_1_434 :=
  ec76579_1706_1_119 ec76579_1706_1_434

private theorem ec76579_1706_1_446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12260) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12260) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12260) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_434) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_71 d) :=
  ec76579_1706_1_105 ec76579_1706_1_434

private theorem ec76579_1706_1_448 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_442 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76579_1706_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76579_1706_1_442

private theorem ec76579_1706_1_461 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311 ec76579_1706_1_34 ec76579_1706_1_248 :=
  ec76579_1706_1_331 ec76579_1706_1_34 ec76579_1706_1_21 ec76579_1706_1_248 ec76579_1706_1_342

private theorem ec76579_1706_1_463 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308 ec76579_1706_1_28 ec76579_1706_1_250 :=
  ec76579_1706_1_343 ec76579_1706_1_28 ec76579_1706_1_16 ec76579_1706_1_250 ec76579_1706_1_329

private theorem ec76579_1706_1_467 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 ec76579_1706_1_73 ec76579_1706_1_317 :=
  ec76579_1706_1_396 ec76579_1706_1_73 ec76579_1706_1_16 ec76579_1706_1_317 ec76579_1706_1_387

private theorem ec76579_1706_1_470 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363 ec76579_1706_1_35 ec76579_1706_1_246 :=
  ec76579_1706_1_416 ec76579_1706_1_35 ec76579_1706_1_252 ec76579_1706_1_246 ec76579_1706_1_417

private theorem ec76579_1706_1_472 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308 ec76579_1706_1_1 ec76579_1706_1_156 :=
  ec76579_1706_1_343 ec76579_1706_1_1 ec76579_1706_1_19 ec76579_1706_1_156 ec76579_1706_1_463

private theorem ec76579_1706_1_474 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_311 ec76579_1706_1_5 ec76579_1706_1_145 :=
  ec76579_1706_1_331 ec76579_1706_1_5 ec76579_1706_1_18 ec76579_1706_1_145 ec76579_1706_1_461

private theorem ec76579_1706_1_478 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_434 ec76579_1706_1_34 ec76579_1706_1_386 :=
  ec76579_1706_1_443 ec76579_1706_1_34 ec76579_1706_1_21 ec76579_1706_1_386 ec76579_1706_1_445

private theorem ec76579_1706_1_481 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363 ec76579_1706_1_6 ec76579_1706_1_166 :=
  ec76579_1706_1_416 ec76579_1706_1_6 ec76579_1706_1_19 ec76579_1706_1_166 ec76579_1706_1_470

private theorem ec76579_1706_1_482 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 ec76579_1706_1_27 ec76579_1706_1_244 :=
  ec76579_1706_1_396 ec76579_1706_1_27 ec76579_1706_1_18 ec76579_1706_1_244 ec76579_1706_1_467

private theorem ec76579_1706_1_488 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 ec76579_1706_1_14 ec76579_1706_1_131 :=
  ec76579_1706_1_396 ec76579_1706_1_14 ec76579_1706_1_39 ec76579_1706_1_131 ec76579_1706_1_482

private theorem ec76579_1706_1_489 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352) ec76579_1706_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_100 ec76579_1706_1_14) :=
  ec76579_1706_1_391 ec76579_1706_1_14 ec76579_1706_1_39 ec76579_1706_1_131 ec76579_1706_1_482

private theorem ec76579_1706_1_490 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12260) ec76579_1706_1_71 ec76579_1706_1_434 ec76579_1706_1_5 ec76579_1706_1_145 :=
  ec76579_1706_1_443 ec76579_1706_1_5 ec76579_1706_1_325 ec76579_1706_1_145 ec76579_1706_1_478

private theorem ec76579_1706_1_495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76579_1706_1_442 (Nat.add ec76579_1706_1_181 ec76579_1706_1_230) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76579_1706_1_442 ec76579_1706_1_112 ec76579_1706_1_49 ec76579_1706_1_181 ec76579_1706_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec76579_1706_1_442 ec76579_1706_1_94 ec76579_1706_1_181 (ec76579_1706_1_448 ec76579_1706_1_39 ec76579_1706_1_99 (nat_lit 2553) (ec76579_1706_1_446 (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12260)) ec76579_1706_1_490))) (ec76579_1706_1_448 ec76579_1706_1_21 ec76579_1706_1_209 (nat_lit 256) (ec76579_1706_1_446 ec76579_1706_1_34 ec76579_1706_1_21 ec76579_1706_1_386 ec76579_1706_1_445)) (ec76579_1706_1_107 ec76579_1706_1_311 (Nat.add ec76579_1706_1_265 ec76579_1706_1_289) ec76579_1706_1_112 ec76579_1706_1_49 ec76579_1706_1_152 ec76579_1706_1_223 (ec76579_1706_1_346 ec76579_1706_1_39 ec76579_1706_1_121 (nat_lit 2553) (ec76579_1706_1_327 (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12260)) ec76579_1706_1_474)) (ec76579_1706_1_346 ec76579_1706_1_21 ec76579_1706_1_216 (nat_lit 256) (ec76579_1706_1_327 ec76579_1706_1_34 ec76579_1706_1_21 ec76579_1706_1_248 ec76579_1706_1_342)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76579_1706_1_341 ec76579_1706_1_265 ec76579_1706_1_289 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76579_1706_1_341 ec76579_1706_1_52 ec76579_1706_1_94 ec76579_1706_1_197 ec76579_1706_1_181 (ec76579_1706_1_346 ec76579_1706_1_18 ec76579_1706_1_151 (nat_lit 256) (ec76579_1706_1_327 ec76579_1706_1_5 ec76579_1706_1_18 ec76579_1706_1_145 ec76579_1706_1_461)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76579_1706_1_341 ec76579_1706_1_39 ec76579_1706_1_99 (nat_lit 2553) (ec76579_1706_1_330 (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12260)) ec76579_1706_1_474)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 15332) ec76579_1706_1_100 ec76579_1706_1_352 (Nat.add ec76579_1706_1_288 ec76579_1706_1_453) ec76579_1706_1_52 ec76579_1706_1_94 (Nat.mul (nat_lit 256) ec76579_1706_1_224) (Nat.mul (nat_lit 2553) ec76579_1706_1_208) (ec76579_1706_1_405 ec76579_1706_1_18 ec76579_1706_1_224 (nat_lit 256) (ec76579_1706_1_391 ec76579_1706_1_27 ec76579_1706_1_18 ec76579_1706_1_244 ec76579_1706_1_467)) (ec76579_1706_1_404 ec76579_1706_1_39 ec76579_1706_1_208 (nat_lit 2553) (ec76579_1706_1_394 ec76579_1706_1_14 ec76579_1706_1_39 ec76579_1706_1_131 ec76579_1706_1_482)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec76579_1706_1_403 ec76579_1706_1_288 ec76579_1706_1_453 Bool.false Bool.false (ec76579_1706_1_400 ec76579_1706_1_263 Bool.false (nat_lit 767) (ec76579_1706_1_408 ec76579_1706_1_20 ec76579_1706_1_39 ec76579_1706_1_180 ec76579_1706_1_207 (ec76579_1706_1_394 (nat_lit 1) ec76579_1706_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15332)) ec76579_1706_1_488) ec76579_1706_1_489 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec76579_1706_1_20 ec76579_1706_1_252 ec76579_1706_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec76579_1706_1_20 ec76579_1706_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)) ec76579_1706_1_431))) (ec76579_1706_1_403 ec76579_1706_1_323 ec76579_1706_1_375 Bool.false Bool.false (ec76579_1706_1_408 ec76579_1706_1_50 ec76579_1706_1_80 ec76579_1706_1_240 ec76579_1706_1_232 (ec76579_1706_1_404 ec76579_1706_1_16 ec76579_1706_1_238 (nat_lit 256) (ec76579_1706_1_394 ec76579_1706_1_73 ec76579_1706_1_16 ec76579_1706_1_317 ec76579_1706_1_387)) (ec76579_1706_1_405 ec76579_1706_1_39 ec76579_1706_1_207 (nat_lit 1785) ec76579_1706_1_489) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 11236) ec76579_1706_1_61 ec76579_1706_1_308 (Nat.add ec76579_1706_1_287 ec76579_1706_1_305) ec76579_1706_1_50 ec76579_1706_1_80 (Nat.mul (nat_lit 256) ec76579_1706_1_202) (Nat.mul (nat_lit 1785) ec76579_1706_1_118) (ec76579_1706_1_347 ec76579_1706_1_16 ec76579_1706_1_202 (nat_lit 256) (ec76579_1706_1_328 ec76579_1706_1_28 ec76579_1706_1_16 ec76579_1706_1_250 ec76579_1706_1_329)) (ec76579_1706_1_348 ec76579_1706_1_39 ec76579_1706_1_118 (nat_lit 1785) (ec76579_1706_1_332 (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11236)) ec76579_1706_1_472)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76579_1706_1_336 ec76579_1706_1_287 ec76579_1706_1_305 Bool.false Bool.false (ec76579_1706_1_345 ec76579_1706_1_264 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76579_1706_1_336 ec76579_1706_1_53 ec76579_1706_1_93 ec76579_1706_1_201 ec76579_1706_1_178 (ec76579_1706_1_348 ec76579_1706_1_19 ec76579_1706_1_171 (nat_lit 256) (ec76579_1706_1_332 ec76579_1706_1_1 ec76579_1706_1_19 ec76579_1706_1_156 ec76579_1706_1_463)) (ec76579_1706_1_347 ec76579_1706_1_39 ec76579_1706_1_128 (nat_lit 595) (ec76579_1706_1_328 (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11236)) ec76579_1706_1_472)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5784) ec76579_1706_1_68 ec76579_1706_1_363 (Nat.add ec76579_1706_1_277 ec76579_1706_1_301) ec76579_1706_1_53 ec76579_1706_1_93 (Nat.mul (nat_lit 256) ec76579_1706_1_177) (Nat.mul (nat_lit 595) ec76579_1706_1_102) (ec76579_1706_1_429 ec76579_1706_1_19 ec76579_1706_1_177 (nat_lit 256) (ec76579_1706_1_414 ec76579_1706_1_6 ec76579_1706_1_19 ec76579_1706_1_166 ec76579_1706_1_470)) (ec76579_1706_1_427 ec76579_1706_1_39 ec76579_1706_1_102 (nat_lit 595) (ec76579_1706_1_411 (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec76579_1706_1_481)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76579_1706_1_419 ec76579_1706_1_277 ec76579_1706_1_301 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76579_1706_1_419 ec76579_1706_1_257 Bool.false (nat_lit 594) (ec76579_1706_1_424 ec76579_1706_1_252 ec76579_1706_1_39 ec76579_1706_1_214 ec76579_1706_1_103 (ec76579_1706_1_411 ec76579_1706_1_35 ec76579_1706_1_252 ec76579_1706_1_246 ec76579_1706_1_417) (ec76579_1706_1_414 (nat_lit 1) ec76579_1706_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec76579_1706_1_481) ec76579_1706_1_431)) (ec76579_1706_1_424 ec76579_1706_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec76579_1706_1_252) ec76579_1706_1_211 ec76579_1706_1_227 (ec76579_1706_1_427 ec76579_1706_1_19 ec76579_1706_1_174 (nat_lit 256) (ec76579_1706_1_411 ec76579_1706_1_6 ec76579_1706_1_19 ec76579_1706_1_166 ec76579_1706_1_470)) (ec76579_1706_1_429 ec76579_1706_1_252 ec76579_1706_1_217 (nat_lit 595) (ec76579_1706_1_414 ec76579_1706_1_35 ec76579_1706_1_252 ec76579_1706_1_246 ec76579_1706_1_417)) ec76579_1706_1_187.2))))) (ec76579_1706_1_345 ec76579_1706_1_284 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec76579_1706_1_336 ec76579_1706_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec76579_1706_1_19) ec76579_1706_1_193 ec76579_1706_1_218 (ec76579_1706_1_332 ec76579_1706_1_28 ec76579_1706_1_16 ec76579_1706_1_250 ec76579_1706_1_329) (ec76579_1706_1_347 ec76579_1706_1_19 ec76579_1706_1_183 (nat_lit 3) (ec76579_1706_1_328 ec76579_1706_1_1 ec76579_1706_1_19 ec76579_1706_1_156 ec76579_1706_1_463)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))))))) (ec76579_1706_1_400 ec76579_1706_1_360 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec76579_1706_1_390 ec76579_1706_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76579_1706_1_45 ec76579_1706_1_16) ec76579_1706_1_225 ec76579_1706_1_314 (ec76579_1706_1_394 ec76579_1706_1_27 ec76579_1706_1_18 ec76579_1706_1_244 ec76579_1706_1_467) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec76579_1706_1_390 ec76579_1706_1_45 ec76579_1706_1_16 ec76579_1706_1_195 ec76579_1706_1_236 (ec76579_1706_1_405 ec76579_1706_1_20 ec76579_1706_1_144 (nat_lit 3) (ec76579_1706_1_391 (nat_lit 1) ec76579_1706_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15332)) ec76579_1706_1_488)) (ec76579_1706_1_391 ec76579_1706_1_73 ec76579_1706_1_16 ec76579_1706_1_317 ec76579_1706_1_387)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76579_1706_1_341 ec76579_1706_1_269 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76579_1706_1_341 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_1706_1_18) ec76579_1706_1_21 ec76579_1706_1_155 ec76579_1706_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec76579_1706_1_341 ec76579_1706_1_18 ec76579_1706_1_155 (ec76579_1706_1_330 ec76579_1706_1_5 ec76579_1706_1_18 ec76579_1706_1_145 ec76579_1706_1_461)) (ec76579_1706_1_330 ec76579_1706_1_34 ec76579_1706_1_21 ec76579_1706_1_248 ec76579_1706_1_342) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 1000))))))

namespace Frame

variable {p} (c : Frame p)

private theorem ec76579_4939_1_157_q846_oai :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel))

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_157_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_157_q846_oai
