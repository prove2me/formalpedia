-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1251_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:56:16.167678+00:00
-- url     : https://prove2.me/submissions/e8dca3d7-c941-40ed-8230-37b16767cccd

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
import Definitions.hex_7f.hex_0a.Def_OAIQ846ER019
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Frame

variable {p} (c : Frame p)

private theorem ec76579_4939_1_30 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec76579_4939_1_31 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec76579_4939_1_30 p).1

private theorem ec76579_4939_1_42 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_22 p c)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec76579_4939_1_22 p c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c))) (And (@LT.lt Real Real.instLT (ec76579_4939_1_22 p c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec76579_4939_1_22 p c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c))) (@LE.le Real Real.instLE (ec76579_4939_1_22 p c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec76579_4939_1_22 p c)

private theorem ec76579_4939_1_53 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_22 p c))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ (ec76579_4939_1_42 p c).1

private theorem ec76579_4939_1_161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76579_4939_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37 ((by decide +kernel))

private theorem ec76579_4939_1_166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76579_4939_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec76579_4939_1_161 p).2

private theorem ec76579_4939_1_182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76579_4939_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec76579_4939_1_166 p).2.1

private theorem ec76579_4939_1_259 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76579_4939_1_223) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec76579_4939_1_223 Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec76579_4939_1_338 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (ec76579_4939_1_322 P) (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_322 P)) (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec76579_4939_1_322 P) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P)) (ec76579_4939_1_322 P)) (And (@LE.le Real Real.instLE (ec76579_4939_1_322 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_322 P))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_322 P)))))) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.true (ec76579_4939_1_322 P)).2

private theorem ec76579_4939_1_340 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_322 P)) (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec76579_4939_1_322 P) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P)) (ec76579_4939_1_322 P)) (And (@LE.le Real Real.instLE (ec76579_4939_1_322 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_322 P))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_322 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_322 P))))) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec76579_4939_1_338 P).2

private theorem ec76579_4939_1_822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

private theorem ec76579_4939_1_823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

private theorem ec76579_4939_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_288 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

private theorem ec76579_4939_1_825 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

private theorem ec76579_4939_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_834 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_897 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_284 (ec76579_4939_1_811 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_284 (ec76579_4939_1_333 P) (ec76579_4939_1_811 p c P) (ec76579_4939_1_823 p c P)

private theorem ec76579_4939_1_910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_281 (ec76579_4939_1_786 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_281 (ec76579_4939_1_355 P) (ec76579_4939_1_786 p c P) (ec76579_4939_1_897 p c P)

private theorem ec76579_4939_1_919 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_277 (ec76579_4939_1_781 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_277 (ec76579_4939_1_90 p) (ec76579_4939_1_781 p c P) (ec76579_4939_1_910 p c P)

private theorem ec76579_4939_1_925 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_271 (ec76579_4939_1_775 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_271 (ec76579_4939_1_225 p) (ec76579_4939_1_775 p c P) (ec76579_4939_1_919 p c P)

private theorem ec76579_4939_1_928 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_268 (ec76579_4939_1_757 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_268 (ec76579_4939_1_47 p c) (ec76579_4939_1_757 p c P) (ec76579_4939_1_925 p c P)

private theorem ec76579_4939_1_932 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_257 (ec76579_4939_1_752 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_257 (ec76579_4939_1_26 p) (ec76579_4939_1_752 p c P) (ec76579_4939_1_928 p c P)

private theorem ec76579_4939_1_933 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (ec76579_4939_1_26 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 ec76579_4939_1_257) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_822 p c P ec76579_4939_1_257 (ec76579_4939_1_26 p) (ec76579_4939_1_752 p c P) (ec76579_4939_1_928 p c P)

private theorem ec76579_4939_1_939 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_102 p c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_288 ec76579_4939_1_247) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_824 p c P ec76579_4939_1_247 (ec76579_4939_1_102 p c) (ec76579_4939_1_745 p c P) (ec76579_4939_1_932 p c P)

private theorem ec76579_4939_1_940 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_247 (ec76579_4939_1_745 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_247 (ec76579_4939_1_102 p c) (ec76579_4939_1_745 p c P) (ec76579_4939_1_932 p c P)

private theorem ec76579_4939_1_943 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (ec76579_4939_1_236 p) ec76579_4939_1_347 → @Eq Real (ec76579_4939_1_236 p) (ec76579_4939_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_445 ec76579_4939_1_347) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_831 p c P (ec76579_4939_1_65 p) (ec76579_4939_1_236 p) ec76579_4939_1_445 ec76579_4939_1_347 (ec76579_4939_1_827 p c P (ec76579_4939_1_26 p) ec76579_4939_1_439 (nat_lit 3) (ec76579_4939_1_824 p c P ec76579_4939_1_257 (ec76579_4939_1_26 p) (ec76579_4939_1_752 p c P) (ec76579_4939_1_928 p c P)))

private theorem ec76579_4939_1_944 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (ec76579_4939_1_90 p) ec76579_4939_1_464 → @Eq Real (ec76579_4939_1_90 p) (ec76579_4939_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_438 ec76579_4939_1_464) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_831 p c P (ec76579_4939_1_39 p) (ec76579_4939_1_90 p) ec76579_4939_1_438 ec76579_4939_1_464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76579_4939_1_821 p c P) (ec76579_4939_1_26 p) ec76579_4939_1_438 (ec76579_4939_1_933 p c P))

private theorem ec76579_4939_1_949 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (ec76579_4939_1_67 p c) ec76579_4939_1_446 → @Eq Real (ec76579_4939_1_102 p c) (ec76579_4939_1_67 p c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_429 ec76579_4939_1_446) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_834 p c P (ec76579_4939_1_102 p c) (ec76579_4939_1_67 p c) ec76579_4939_1_429 ec76579_4939_1_446 (ec76579_4939_1_939 p c P)

private theorem ec76579_4939_1_954 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_229 (ec76579_4939_1_742 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_229 ec76579_4939_1_28 (ec76579_4939_1_742 p c P) (ec76579_4939_1_940 p c P)

private theorem ec76579_4939_1_961 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_212 (ec76579_4939_1_737 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_212 ec76579_4939_1_23 (ec76579_4939_1_737 p c P) (ec76579_4939_1_954 p c P)

private theorem ec76579_4939_1_975 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_199 (ec76579_4939_1_734 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_199 ec76579_4939_1_27 (ec76579_4939_1_734 p c P) (ec76579_4939_1_961 p c P)

private theorem ec76579_4939_1_984 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_288 ec76579_4939_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_824 p c P ec76579_4939_1_192 ec76579_4939_1_25 (ec76579_4939_1_725 p c P) (ec76579_4939_1_975 p c P)

private theorem ec76579_4939_1_985 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_192 (ec76579_4939_1_725 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_192 ec76579_4939_1_25 (ec76579_4939_1_725 p c P) (ec76579_4939_1_975 p c P)

private theorem ec76579_4939_1_991 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) ec76579_4939_1_233 ec76579_4939_1_373 → @Eq Real ec76579_4939_1_233 ec76579_4939_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_387 ec76579_4939_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_831 p c P ec76579_4939_1_25 ec76579_4939_1_233 ec76579_4939_1_387 ec76579_4939_1_373 (ec76579_4939_1_984 p c P)

private theorem ec76579_4939_1_995 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) ec76579_4939_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 ec76579_4939_1_172) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_822 p c P ec76579_4939_1_172 ec76579_4939_1_233 (ec76579_4939_1_717 p c P) (ec76579_4939_1_985 p c P)

private theorem ec76579_4939_1_996 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_172 (ec76579_4939_1_717 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_172 ec76579_4939_1_233 (ec76579_4939_1_717 p c P) (ec76579_4939_1_985 p c P)

private theorem ec76579_4939_1_997 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec76579_4939_1_90 p) (ec76579_4939_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_438 ec76579_4939_1_464) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_944 p c P (ec76579_4939_1_822 p c P ec76579_4939_1_277 (ec76579_4939_1_90 p) (ec76579_4939_1_781 p c P) (ec76579_4939_1_910 p c P))

private theorem ec76579_4939_1_998 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_438 ec76579_4939_1_464) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_997 p c P (ec76579_4939_1_31 p)

private theorem ec76579_4939_1_1002 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ (nat_lit 127)) ec76579_4939_1_612) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_833 p c P ec76579_4939_1_612 Bool.false (nat_lit 127) (ec76579_4939_1_998 p c P)

private theorem ec76579_4939_1_1005 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_151 (ec76579_4939_1_686 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_151 (ec76579_4939_1_334 P) (ec76579_4939_1_686 p c P) (ec76579_4939_1_996 p c P)

private theorem ec76579_4939_1_1015 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (ec76579_4939_1_236 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 ec76579_4939_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_822 p c P ec76579_4939_1_118 (ec76579_4939_1_236 p) (ec76579_4939_1_675 p c P) (ec76579_4939_1_1005 p c P)

private theorem ec76579_4939_1_1022 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec76579_4939_1_102 p c) (ec76579_4939_1_67 p c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_429 ec76579_4939_1_446) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_949 p c P (ec76579_4939_1_824 p c P ec76579_4939_1_268 (ec76579_4939_1_47 p c) (ec76579_4939_1_757 p c P) (ec76579_4939_1_925 p c P))

private theorem ec76579_4939_1_1023 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_429 ec76579_4939_1_446) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1022 p c P (ec76579_4939_1_53 p c)

private theorem ec76579_4939_1_1030 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ (nat_lit 127)) ec76579_4939_1_589) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_833 p c P ec76579_4939_1_589 Bool.false (nat_lit 127) (ec76579_4939_1_1023 p c P)

private theorem ec76579_4939_1_1043 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) ec76579_4939_1_544 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_604 ec76579_4939_1_544) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_829 p c P ec76579_4939_1_604 ec76579_4939_1_544 Bool.false Bool.false (ec76579_4939_1_1030 p c P)

private theorem ec76579_4939_1_1073 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_642 ec76579_4939_1_619) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_829 p c P ec76579_4939_1_642 ec76579_4939_1_619 Bool.false Bool.false (ec76579_4939_1_833 p c P ec76579_4939_1_639 Bool.false (nat_lit 127) (ec76579_4939_1_831 p c P (ec76579_4939_1_333 P) (ec76579_4939_1_355 P) ec76579_4939_1_480 ec76579_4939_1_470 (ec76579_4939_1_824 p c P ec76579_4939_1_284 (ec76579_4939_1_333 P) (ec76579_4939_1_811 p c P) (ec76579_4939_1_823 p c P)) (ec76579_4939_1_822 p c P ec76579_4939_1_281 (ec76579_4939_1_355 P) (ec76579_4939_1_786 p c P) (ec76579_4939_1_897 p c P)) (ec76579_4939_1_340 P).2.2.2)) (ec76579_4939_1_1002 p c P)

private theorem ec76579_4939_1_1079 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) ec76579_4939_1_738 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_723 ec76579_4939_1_738) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_829 p c P ec76579_4939_1_723 ec76579_4939_1_738 Bool.false Bool.false (ec76579_4939_1_1073 p c P)

private theorem ec76579_4939_1_1090 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec76579_4939_1_236 p) (ec76579_4939_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_445 ec76579_4939_1_347) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_943 p c P (ec76579_4939_1_1015 p c P)

private theorem ec76579_4939_1_1091 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_445 ec76579_4939_1_347) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1090 p c P (ec76579_4939_1_182 p)

private theorem ec76579_4939_1_1096 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ (nat_lit 127)) ec76579_4939_1_552) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_833 p c P ec76579_4939_1_552 Bool.false (nat_lit 127) (ec76579_4939_1_1091 p c P)

private theorem ec76579_4939_1_1102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) ec76579_4939_1_705 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_558 ec76579_4939_1_705) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_829 p c P ec76579_4939_1_558 ec76579_4939_1_705 Bool.false Bool.false (ec76579_4939_1_1096 p c P)

private theorem ec76579_4939_1_1105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec76579_4939_1_233 ec76579_4939_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_387 ec76579_4939_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_991 p c P (ec76579_4939_1_995 p c P)

private theorem ec76579_4939_1_1109 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_387 ec76579_4939_1_373) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1105 p c P ec76579_4939_1_259

private theorem ec76579_4939_1_1111 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_539) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_833 p c P ec76579_4939_1_539 Bool.false (nat_lit 255) (ec76579_4939_1_1109 p c P)

private theorem ec76579_4939_1_1195 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_604 ec76579_4939_1_544) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1043 p c P (ec76579_4939_1_1111 p c P)

private theorem ec76579_4939_1_1235 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_558 ec76579_4939_1_705) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1102 p c P (ec76579_4939_1_1195 p c P)

private theorem ec76579_4939_1_1251_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_723 ec76579_4939_1_738) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1079 p c P (ec76579_4939_1_1235 p c P)

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1251_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1251_q846_oai
