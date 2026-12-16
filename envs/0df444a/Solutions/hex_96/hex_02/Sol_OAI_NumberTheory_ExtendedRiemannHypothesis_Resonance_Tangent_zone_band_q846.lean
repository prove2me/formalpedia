-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_band_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:24:25.90216+00:00
-- url     : https://prove2.me/submissions/007b4a4d-56e4-41ec-86dd-f08ef9d93b2b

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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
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
import Mathlib.Data.Finset.Defs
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
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_3c.hex_a3.Def_OAIQ846ER023
import Definitions.hex_ba.hex_c3.Def_OAIQ846ER041

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec95076_3109_1_4 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_3109_1_19 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3109_1_1 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3109_1_1 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3109_1_1 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3109_1_1 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3109_1_1 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3109_1_1 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3109_1_1 q p) → @LE.le Real Real.instLE (ec95076_3109_1_1 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3109_1_1 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_3109_1_1 q p)

private theorem ec95076_3109_1_45 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3109_1_1 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3109_1_1 q p) ec95076_3109_1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3109_1_1 q p) ec95076_3109_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_3109_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3109_1_1 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3109_1_1 q p) → @LE.le Real Real.instLE (ec95076_3109_1_1 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_3109_1_1 q p) ec95076_3109_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_3109_1_19 q p ec95076_3109_1_20 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_3109_1_59 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_3109_1_56 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_3109_1_56 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3109_1_56 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_3109_1_56 q p))) (And (@LT.lt Real Real.instLT (ec95076_3109_1_56 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_3109_1_56 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_3109_1_56 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_3109_1_56 q p))) (@LE.le Real Real.instLE (ec95076_3109_1_56 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_3109_1_56 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_3109_1_56 q p)

private theorem ec95076_3109_1_72 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_3109_1_52 ec95076_3109_1_18) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_3109_1_18) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_3109_1_18) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_3109_1_52 ec95076_3109_1_18 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_3109_1_100 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec95076_3109_1_50 (ec95076_3109_1_62 q p)) (ec95076_3109_1_62 q p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec95076_3109_1_50 (ec95076_3109_1_62 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec95076_3109_1_115 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108 ec95076_3109_1_16 ec95076_3109_1_108 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108

private theorem ec95076_3109_1_116 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108

private theorem ec95076_3109_1_117 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3109_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108

private theorem ec95076_3109_1_137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_14 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p)

private theorem ec95076_3109_1_138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) ec95076_3109_1_14 (ec95076_3109_1_128 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p)

private theorem ec95076_3109_1_140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3109_1_14 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p)

private theorem ec95076_3109_1_156 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108 ec95076_3109_1_5 ec95076_3109_1_37 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108 ec95076_3109_1_5 ec95076_3109_1_83 ec95076_3109_1_37 ec95076_3109_1_115

private theorem ec95076_3109_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) ec95076_3109_1_2 (ec95076_3109_1_111 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) ec95076_3109_1_2 (ec95076_3109_1_62 q p) (ec95076_3109_1_111 q p) (ec95076_3109_1_138 q p)

private theorem ec95076_3109_1_174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3109_1_68 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)

private theorem ec95076_3109_1_175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)

private theorem ec95076_3109_1_177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_68 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)

private theorem ec95076_3109_1_178 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_68 (ec95076_3109_1_172 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)

private theorem ec95076_3109_1_179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_3109_1_176 q p)

private theorem ec95076_3109_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_67 (ec95076_3109_1_171 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_67 ec95076_3109_1_9 (ec95076_3109_1_171 q p) (ec95076_3109_1_178 q p)

private theorem ec95076_3109_1_191 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3109_1_83 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_3109_1_16 ec95076_3109_1_108 (Nat.add ec95076_3109_1_43 ec95076_3109_1_53) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3109_1_83 (nat_lit 0) (ec95076_3109_1_23 ec95076_3109_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_3109_1_114) (ec95076_3109_1_116 ec95076_3109_1_5 ec95076_3109_1_83 ec95076_3109_1_37 ec95076_3109_1_115) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_3109_1_114 ec95076_3109_1_43 ec95076_3109_1_53 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_3109_1_114 ec95076_3109_1_35 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_3109_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3109_1_24 (nat_lit 0) ec95076_3109_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_3109_1_114) (ec95076_3109_1_117 (nat_lit 1) ec95076_3109_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_3109_1_156) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_3109_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_3109_1_24) ec95076_3109_1_83 ec95076_3109_1_31 ec95076_3109_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_3109_1_114 ec95076_3109_1_24 ec95076_3109_1_29 (nat_lit 10000) (ec95076_3109_1_116 (nat_lit 1) ec95076_3109_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_3109_1_156)) (ec95076_3109_1_117 ec95076_3109_1_5 ec95076_3109_1_83 ec95076_3109_1_37 ec95076_3109_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_3109_1_83 ec95076_3109_1_24 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_3109_1_72)))

private theorem ec95076_3109_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_3109_1_56 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_3109_1_59 q p).2.1 ((ec95076_3109_1_45 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3109_1_83 (ec95076_3109_1_1 q p) ec95076_3109_1_191 (ec95076_3109_1_4 q p)))

private theorem ec95076_3109_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_63 (ec95076_3109_1_170 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_63 ec95076_3109_1_12 (ec95076_3109_1_170 q p) (ec95076_3109_1_190 q p)

private theorem ec95076_3109_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_57 (ec95076_3109_1_169 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_57 ec95076_3109_1_10 (ec95076_3109_1_169 q p) (ec95076_3109_1_193 q p)

private theorem ec95076_3109_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_3109_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_68 ec95076_3109_1_57) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_177 q p ec95076_3109_1_57 ec95076_3109_1_10 (ec95076_3109_1_169 q p) (ec95076_3109_1_193 q p)

private theorem ec95076_3109_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_54 (ec95076_3109_1_166 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_54 ec95076_3109_1_11 (ec95076_3109_1_166 q p) (ec95076_3109_1_194 q p)

private theorem ec95076_3109_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_49 (ec95076_3109_1_164 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_49 (ec95076_3109_1_105 q p) (ec95076_3109_1_164 q p) (ec95076_3109_1_196 q p)

private theorem ec95076_3109_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_48 (ec95076_3109_1_160 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_48 ec95076_3109_1_87 (ec95076_3109_1_160 q p) (ec95076_3109_1_197 q p)

private theorem ec95076_3109_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_44 (ec95076_3109_1_158 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_44 (ec95076_3109_1_13 q p) (ec95076_3109_1_158 q p) (ec95076_3109_1_198 q p)

private theorem ec95076_3109_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)) (ec95076_3109_1_13 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3109_1_68 ec95076_3109_1_44) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_174 q p ec95076_3109_1_44 (ec95076_3109_1_13 q p) (ec95076_3109_1_158 q p) (ec95076_3109_1_198 q p)

private theorem ec95076_3109_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_40 (ec95076_3109_1_152 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_40 (ec95076_3109_1_60 q p) (ec95076_3109_1_152 q p) (ec95076_3109_1_199 q p)

private theorem ec95076_3109_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_34 (ec95076_3109_1_146 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_34 (ec95076_3109_1_65 q p) (ec95076_3109_1_146 q p) (ec95076_3109_1_201 q p)

private theorem ec95076_3109_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_28 (ec95076_3109_1_120 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_28 (ec95076_3109_1_61 q p) (ec95076_3109_1_120 q p) (ec95076_3109_1_202 q p)

private theorem ec95076_3109_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_15 ec95076_3109_1_86 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_15 (ec95076_3109_1_66 q p) ec95076_3109_1_86 (ec95076_3109_1_203 q p)

private theorem ec95076_3109_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_3109_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_68 ec95076_3109_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_177 q p ec95076_3109_1_3 ec95076_3109_1_58 ec95076_3109_1_38 (ec95076_3109_1_204 q p)

private theorem ec95076_3109_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) ec95076_3109_1_3 ec95076_3109_1_38 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_175 q p ec95076_3109_1_3 ec95076_3109_1_58 ec95076_3109_1_38 (ec95076_3109_1_204 q p)

private theorem ec95076_3109_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3109_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add (nat_lit 0) ec95076_3109_1_71) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_187 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_3109_1_24 (nat_lit 0) ec95076_3109_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_3109_1_176 q p)) (ec95076_3109_1_174 q p (nat_lit 1) ec95076_3109_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30320)) (ec95076_3109_1_206 q p))

private theorem ec95076_3109_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add (nat_lit 0) ec95076_3109_1_71) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_207 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec95076_3109_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_3109_1_142) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_142 Bool.false (nat_lit 191) (ec95076_3109_1_179 q p ec95076_3109_1_11 ec95076_3109_1_87 ec95076_3109_1_98 ec95076_3109_1_95 (ec95076_3109_1_177 q p ec95076_3109_1_54 ec95076_3109_1_11 (ec95076_3109_1_166 q p) (ec95076_3109_1_194 q p)) (ec95076_3109_1_174 q p ec95076_3109_1_48 ec95076_3109_1_87 (ec95076_3109_1_160 q p) (ec95076_3109_1_197 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_3109_1_83 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_3109_1_72))

private theorem ec95076_3109_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 2565)) ec95076_3109_1_76) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_76 Bool.true (nat_lit 2565) (ec95076_3109_1_208 q p)

private theorem ec95076_3109_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_3109_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_3109_1_21 ec95076_3109_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_147 ec95076_3109_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_179 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_3109_1_21 ec95076_3109_1_12) ec95076_3109_1_11 ec95076_3109_1_147 ec95076_3109_1_99 (ec95076_3109_1_182 q p ec95076_3109_1_21 ec95076_3109_1_12 ec95076_3109_1_104 ec95076_3109_1_107 (ec95076_3109_1_186 q p ec95076_3109_1_10 ec95076_3109_1_103 (nat_lit 4) (ec95076_3109_1_195 q p)) (ec95076_3109_1_177 q p ec95076_3109_1_63 ec95076_3109_1_12 (ec95076_3109_1_170 q p) (ec95076_3109_1_190 q p))) (ec95076_3109_1_174 q p ec95076_3109_1_54 ec95076_3109_1_11 (ec95076_3109_1_166 q p) (ec95076_3109_1_194 q p))

private theorem ec95076_3109_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3109_1_65 q p) ec95076_3109_1_10)) (Nat.add ec95076_3109_1_84 ec95076_3109_1_103) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_182 q p (ec95076_3109_1_65 q p) ec95076_3109_1_10 ec95076_3109_1_84 ec95076_3109_1_103 (ec95076_3109_1_177 q p ec95076_3109_1_34 (ec95076_3109_1_65 q p) (ec95076_3109_1_146 q p) (ec95076_3109_1_201 q p)) (ec95076_3109_1_195 q p)

private theorem ec95076_3109_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_147 ec95076_3109_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_211 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec95076_3109_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_144 ec95076_3109_1_163) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_144 ec95076_3109_1_163 Bool.false Bool.false (ec95076_3109_1_209 q p)

private theorem ec95076_3109_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_80 ec95076_3109_1_119) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_80 ec95076_3109_1_119 Bool.true Bool.false (ec95076_3109_1_210 q p)

private theorem ec95076_3109_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_3109_1_153) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_153 Bool.false (nat_lit 191) (ec95076_3109_1_213 q p)

private theorem ec95076_3109_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_3109_1_176 q p) (ec95076_3109_1_105 q p) ec95076_3109_1_97 → @Eq Real (ec95076_3109_1_105 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3109_1_65 q p) ec95076_3109_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_135 ec95076_3109_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_179 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3109_1_65 q p) ec95076_3109_1_10) (ec95076_3109_1_105 q p) ec95076_3109_1_135 ec95076_3109_1_97 (ec95076_3109_1_212 q p)

private theorem ec95076_3109_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_3109_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_3109_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_78 ec95076_3109_1_112) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_184 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_3109_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_3109_1_9) ec95076_3109_1_78 ec95076_3109_1_112 (ec95076_3109_1_186 q p ec95076_3109_1_58 ec95076_3109_1_74 (nat_lit 594) (ec95076_3109_1_205 q p)) (ec95076_3109_1_181 q p ec95076_3109_1_9 ec95076_3109_1_110 (nat_lit 256) (ec95076_3109_1_174 q p ec95076_3109_1_67 ec95076_3109_1_9 (ec95076_3109_1_171 q p) (ec95076_3109_1_178 q p)))

private theorem ec95076_3109_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_78 ec95076_3109_1_112) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_218 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_3109_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_3109_1_87 (ec95076_3109_1_13 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_94 ec95076_3109_1_91) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_184 q p ec95076_3109_1_87 (ec95076_3109_1_13 q p) ec95076_3109_1_94 ec95076_3109_1_91 (ec95076_3109_1_177 q p ec95076_3109_1_48 ec95076_3109_1_87 (ec95076_3109_1_160 q p) (ec95076_3109_1_197 q p)) (ec95076_3109_1_200 q p)

private theorem ec95076_3109_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_132 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_155 ec95076_3109_1_132) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_155 ec95076_3109_1_132 Bool.false Bool.false (ec95076_3109_1_216 q p)

private theorem ec95076_3109_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 2)) ec95076_3109_1_139) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_139 Bool.false (nat_lit 2) (ec95076_3109_1_219 q p)

private theorem ec95076_3109_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_3109_1_10 ec95076_3109_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_74 ec95076_3109_1_101) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_179 q p ec95076_3109_1_58 ec95076_3109_1_10 ec95076_3109_1_74 ec95076_3109_1_101 (ec95076_3109_1_205 q p) (ec95076_3109_1_174 q p ec95076_3109_1_57 ec95076_3109_1_10 (ec95076_3109_1_169 q p) (ec95076_3109_1_193 q p))

private theorem ec95076_3109_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_74 ec95076_3109_1_101) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_223 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_3109_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 783)) ec95076_3109_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_127 Bool.false (nat_lit 783) (ec95076_3109_1_224 q p)

private theorem ec95076_3109_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_3109_1_105 q p) (ec95076_3109_1_66 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_96 ec95076_3109_1_79) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_187 q p (ec95076_3109_1_105 q p) (ec95076_3109_1_66 q p) ec95076_3109_1_96 ec95076_3109_1_79 (ec95076_3109_1_177 q p ec95076_3109_1_49 (ec95076_3109_1_105 q p) (ec95076_3109_1_164 q p) (ec95076_3109_1_196 q p)) (ec95076_3109_1_174 q p ec95076_3109_1_15 (ec95076_3109_1_66 q p) ec95076_3109_1_86 (ec95076_3109_1_203 q p))

private theorem ec95076_3109_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_94 ec95076_3109_1_91) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_220 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_3109_1_83 (ec95076_3109_1_1 q p) (ec95076_3109_1_4 q p) ec95076_3109_1_191)

private theorem ec95076_3109_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_3109_1_60 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_3109_1_13 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_88 ec95076_3109_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_185 q p (ec95076_3109_1_60 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_3109_1_13 q p)) ec95076_3109_1_88 ec95076_3109_1_92 (ec95076_3109_1_177 q p ec95076_3109_1_40 (ec95076_3109_1_60 q p) (ec95076_3109_1_152 q p) (ec95076_3109_1_199 q p)) (ec95076_3109_1_181 q p (ec95076_3109_1_13 q p) ec95076_3109_1_91 (nat_lit 3) (ec95076_3109_1_200 q p))

private theorem ec95076_3109_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_88 ec95076_3109_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_228 q p (ec95076_3109_1_45 q p).2.1

private theorem ec95076_3109_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_3109_1_133) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_133 Bool.false (nat_lit 191) (ec95076_3109_1_227 q p)

private theorem ec95076_3109_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_3109_1_131) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_131 Bool.false (nat_lit 15) (ec95076_3109_1_229 q p)

private theorem ec95076_3109_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_136 ec95076_3109_1_151) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_136 ec95076_3109_1_151 Bool.false Bool.false (ec95076_3109_1_230 q p)

private theorem ec95076_3109_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_3109_1_61 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_3109_1_13 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_93 ec95076_3109_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_179 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_3109_1_13 q p)) (ec95076_3109_1_61 q p) ec95076_3109_1_93 ec95076_3109_1_81 (ec95076_3109_1_186 q p (ec95076_3109_1_13 q p) ec95076_3109_1_90 (nat_lit 15) (ec95076_3109_1_177 q p ec95076_3109_1_44 (ec95076_3109_1_13 q p) (ec95076_3109_1_158 q p) (ec95076_3109_1_198 q p))) (ec95076_3109_1_174 q p ec95076_3109_1_28 (ec95076_3109_1_61 q p) (ec95076_3109_1_120 q p) (ec95076_3109_1_202 q p))

private theorem ec95076_3109_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_93 ec95076_3109_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_233 q p (ec95076_3109_1_19 q p ec95076_3109_1_17 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec95076_3109_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_3109_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_3109_1_60 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_89 ec95076_3109_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_179 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_3109_1_60 q p)) (ec95076_3109_1_65 q p) ec95076_3109_1_89 ec95076_3109_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_3109_1_176 q p) (ec95076_3109_1_60 q p) ec95076_3109_1_89 (ec95076_3109_1_174 q p ec95076_3109_1_40 (ec95076_3109_1_60 q p) (ec95076_3109_1_152 q p) (ec95076_3109_1_199 q p))) (ec95076_3109_1_174 q p ec95076_3109_1_34 (ec95076_3109_1_65 q p) (ec95076_3109_1_146 q p) (ec95076_3109_1_201 q p))

private theorem ec95076_3109_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_89 ec95076_3109_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_235 q p (ec95076_3109_1_59 q p).1

private theorem ec95076_3109_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_3109_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_125 Bool.false (nat_lit 15) (ec95076_3109_1_234 q p)

private theorem ec95076_3109_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_3109_1_123) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_123 Bool.false (nat_lit 15) (ec95076_3109_1_236 q p)

private theorem ec95076_3109_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_130 ec95076_3109_1_134) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_130 ec95076_3109_1_134 Bool.false Bool.false (ec95076_3109_1_237 q p)

private theorem ec95076_3109_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_3109_1_105 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_3109_1_65 q p) ec95076_3109_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_135 ec95076_3109_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_217 q p (ec95076_3109_1_174 q p ec95076_3109_1_49 (ec95076_3109_1_105 q p) (ec95076_3109_1_164 q p) (ec95076_3109_1_196 q p))

private theorem ec95076_3109_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_3109_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_3109_1_61 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_77 ec95076_3109_1_82) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_185 q p (ec95076_3109_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_3109_1_61 q p)) ec95076_3109_1_77 ec95076_3109_1_82 (ec95076_3109_1_177 q p ec95076_3109_1_15 (ec95076_3109_1_66 q p) ec95076_3109_1_86 (ec95076_3109_1_203 q p)) (ec95076_3109_1_177 q p ec95076_3109_1_28 (ec95076_3109_1_61 q p) (ec95076_3109_1_120 q p) (ec95076_3109_1_202 q p))

private theorem ec95076_3109_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_77 ec95076_3109_1_82) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_241 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_3109_1_55 q p)).1

private theorem ec95076_3109_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_3109_1_121) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_121 Bool.false (nat_lit 15) (ec95076_3109_1_242 q p)

private theorem ec95076_3109_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_126 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_122 ec95076_3109_1_126) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_122 ec95076_3109_1_126 Bool.false Bool.false (ec95076_3109_1_243 q p)

private theorem ec95076_3109_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_135 ec95076_3109_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_240 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_3109_1_102 q p) (ec95076_3109_1_62 q p) Bool.false (nat_lit 2) (nat_lit 1) (ec95076_3109_1_100 q p) (@Eq.refl Bool Bool.true)).1 (ec95076_3109_1_192 q p))

private theorem ec95076_3109_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_149 ec95076_3109_1_143) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_149 ec95076_3109_1_143 Bool.false Bool.false (ec95076_3109_1_180 q p ec95076_3109_1_148 Bool.false (nat_lit 191) (ec95076_3109_1_179 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_3109_1_9) ec95076_3109_1_12 ec95076_3109_1_113 ec95076_3109_1_106 (ec95076_3109_1_186 q p ec95076_3109_1_9 ec95076_3109_1_109 (nat_lit 4) (ec95076_3109_1_177 q p ec95076_3109_1_67 ec95076_3109_1_9 (ec95076_3109_1_171 q p) (ec95076_3109_1_178 q p))) (ec95076_3109_1_174 q p ec95076_3109_1_63 ec95076_3109_1_12 (ec95076_3109_1_170 q p) (ec95076_3109_1_190 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec95076_3109_1_222 q p)

private theorem ec95076_3109_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_3109_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_150 Bool.false (nat_lit 15) (ec95076_3109_1_245 q p)

private theorem ec95076_3109_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_3109_1_58 ec95076_3109_1_24 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_73 ec95076_3109_1_75) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_179 q p ec95076_3109_1_24 ec95076_3109_1_58 ec95076_3109_1_73 ec95076_3109_1_75 (ec95076_3109_1_177 q p (nat_lit 1) ec95076_3109_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30320)) (ec95076_3109_1_206 q p)) (ec95076_3109_1_174 q p ec95076_3109_1_3 ec95076_3109_1_58 ec95076_3109_1_38 (ec95076_3109_1_204 q p))

private theorem ec95076_3109_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_73 ec95076_3109_1_75) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_248 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_3109_1_58 ec95076_3109_1_24 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec95076_3109_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_161 ec95076_3109_1_162) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_161 ec95076_3109_1_162 Bool.false Bool.false (ec95076_3109_1_246 q p)

private theorem ec95076_3109_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.mul (Nat.succ (nat_lit 2565)) ec95076_3109_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_180 q p ec95076_3109_1_118 Bool.false (nat_lit 2565) (ec95076_3109_1_249 q p)

private theorem ec95076_3109_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_155 ec95076_3109_1_132) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_221 q p (ec95076_3109_1_225 q p)

private theorem ec95076_3109_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_130 ec95076_3109_1_134) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_239 q p (ec95076_3109_1_231 q p)

private theorem ec95076_3109_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_80 ec95076_3109_1_119) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_215 q p (ec95076_3109_1_251 q p)

private theorem ec95076_3109_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_136 ec95076_3109_1_151) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_232 q p (ec95076_3109_1_247 q p)

private theorem ec95076_3109_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_122 ec95076_3109_1_126) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_244 q p (ec95076_3109_1_238 q p)

private theorem ec95076_3109_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_157 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_154 ec95076_3109_1_157) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_154 ec95076_3109_1_157 Bool.false Bool.false (ec95076_3109_1_256 q p)

private theorem ec95076_3109_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_144 ec95076_3109_1_163) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_214 q p (ec95076_3109_1_252 q p)

private theorem ec95076_3109_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) ec95076_3109_1_173 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_168 ec95076_3109_1_173) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p ec95076_3109_1_168 ec95076_3109_1_173 Bool.false Bool.false (ec95076_3109_1_258 q p)

private theorem ec95076_3109_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_161 ec95076_3109_1_162) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_250 q p (ec95076_3109_1_255 q p)

private theorem ec95076_3109_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_154 ec95076_3109_1_157) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_257 q p (ec95076_3109_1_253 q p)

private theorem ec95076_3109_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add ec95076_3109_1_168 ec95076_3109_1_173) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_259 q p (ec95076_3109_1_260 q p)

private theorem ec95076_3109_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3109_1_176 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_183 q p

private theorem ec95076_3109_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) ec95076_3109_1_14 (ec95076_3109_1_128 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_138 q p

private theorem ec95076_3109_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_3109_1_14 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_137 q p

private theorem ec95076_3109_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) ec95076_3109_1_2 (ec95076_3109_1_111 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_165 q p

private theorem ec95076_3109_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_3109_1_14 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3109_1_140 q p

private theorem ec95076_3109_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_3109_1_64 q p) (ec95076_3109_1_102 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_3109_1_64 q p) (ec95076_3109_1_102 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 30320) ec95076_3109_1_68 (ec95076_3109_1_172 q p) (Nat.add ec95076_3109_1_188 ec95076_3109_1_189) (ec95076_3109_1_265 q p ec95076_3109_1_188 ec95076_3109_1_189 Bool.true Bool.false (ec95076_3109_1_265 q p ec95076_3109_1_159 ec95076_3109_1_167 Bool.true Bool.false (ec95076_3109_1_265 q p ec95076_3109_1_129 ec95076_3109_1_145 Bool.true Bool.true (ec95076_3109_1_180 q p ec95076_3109_1_124 Bool.true (nat_lit 15) (ec95076_3109_1_226 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_3109_1_264 q p) (ec95076_3109_1_268 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_3109_1_268 q p) (ec95076_3109_1_264 q p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_3109_1_14 (ec95076_3109_1_128 q p) (Nat.add ec95076_3109_1_46 ec95076_3109_1_51) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_3109_1_264 q p) (nat_lit 0) (ec95076_3109_1_26 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_3109_1_263 q p)) (ec95076_3109_1_269 q p (nat_lit 1) (ec95076_3109_1_264 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_3109_1_271 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_3109_1_263 q p) ec95076_3109_1_46 ec95076_3109_1_51 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_3109_1_263 q p) ec95076_3109_1_41 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_3109_1_263 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_3109_1_267 q p) (nat_lit 0) ec95076_3109_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_3109_1_263 q p)) (ec95076_3109_1_272 q p ec95076_3109_1_2 (ec95076_3109_1_267 q p) (ec95076_3109_1_270 q p) (ec95076_3109_1_266 q p)) (ec95076_3109_1_192 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_3109_1_263 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_3109_1_267 q p)) (ec95076_3109_1_264 q p) ec95076_3109_1_39 ec95076_3109_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_3109_1_263 q p) (ec95076_3109_1_267 q p) ec95076_3109_1_36 (nat_lit 2) (ec95076_3109_1_269 q p ec95076_3109_1_2 (ec95076_3109_1_267 q p) (ec95076_3109_1_270 q p) (ec95076_3109_1_266 q p))) (ec95076_3109_1_272 q p (nat_lit 1) (ec95076_3109_1_264 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_3109_1_271 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec95076_3109_1_264 q p) (ec95076_3109_1_267 q p) Bool.false (nat_lit 2) (nat_lit 0) (ec95076_3109_1_100 q p)))))))) (ec95076_3109_1_254 q p)) (ec95076_3109_1_261 q p)) (ec95076_3109_1_262 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem zone_band_q846_oai (h : P ∈ l.zone i) : P 0 / i ∈ Set.Icc 1 (q : ℝ) := by
  obtain ⟨_, _⟩ := in_band (h.1.trans_le (by 
                                               exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_3109_1_64 q p) (ec95076_3109_1_102 q p)) (ec95076_3109_1_273 q p))))
  exact ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩

/-! ### The degree-zero controller -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_band_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_band_q846_oai
