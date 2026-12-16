-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3393_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T17:02:37.660501+00:00
-- url     : https://prove2.me/submissions/0e0a5bf9-b434-4505-9ae9-cc7e119c137a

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
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec64359_4088_1_105 :
    ∀ (b : Nat), @LE.le Nat instLENat ec64359_4088_1_63 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec64359_4088_1_63) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec64359_4088_1_63

private theorem ec64359_4088_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s ec64359_4088_1_65 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_148 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec64359_4088_1_65 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_400 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_391 → @LE.le Real Real.instLE ec64359_4088_1_391 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_391

private theorem ec64359_4088_1_499 :
    ∀ (q : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_4088_1_390 (ec64359_4088_1_54 q)) (ec64359_4088_1_54 q) Bool.false (nat_lit 100) (nat_lit 1) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec64359_4088_1_390 (ec64359_4088_1_54 q) Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec64359_4088_1_590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_65 d) :=
  ec64359_4088_1_113 ec64359_4088_1_547

private theorem ec64359_4088_1_591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547 ec64359_4088_1_65 ec64359_4088_1_547 :=
  ec64359_4088_1_136 ec64359_4088_1_547

private theorem ec64359_4088_1_592 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_65 d) :=
  ec64359_4088_1_114 ec64359_4088_1_547

private theorem ec64359_4088_1_703 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_76 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q)

private theorem ec64359_4088_1_709 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q) ec64359_4088_1_76 (ec64359_4088_1_612 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q)

private theorem ec64359_4088_1_716 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_76 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q)

private theorem ec64359_4088_1_1238 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547 ec64359_4088_1_20 ec64359_4088_1_262 :=
  ec64359_4088_1_130 ec64359_4088_1_547 ec64359_4088_1_20 ec64359_4088_1_391 ec64359_4088_1_262 ec64359_4088_1_591

private theorem ec64359_4088_1_1360 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q) ec64359_4088_1_7 (ec64359_4088_1_195 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q) ec64359_4088_1_7 (ec64359_4088_1_501 q) (ec64359_4088_1_195 q) (ec64359_4088_1_709 q)

private theorem ec64359_4088_1_1880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_577 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

private theorem ec64359_4088_1_1882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

private theorem ec64359_4088_1_1883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

private theorem ec64359_4088_1_1884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_577 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

private theorem ec64359_4088_1_1885 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1892 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1893 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1927 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_391 :=
  ec64359_4088_1_148 ec64359_4088_1_547 ec64359_4088_1_522 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_391 (nat_lit 0) ec64359_4088_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_4088_1_594) (ec64359_4088_1_590 ec64359_4088_1_20 ec64359_4088_1_391 ec64359_4088_1_262 ec64359_4088_1_591) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_594 ec64359_4088_1_275 ec64359_4088_1_386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_594 ec64359_4088_1_202 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_4088_1_594 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_4088_1_594) (ec64359_4088_1_592 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec64359_4088_1_1238) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_4088_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec64359_4088_1_109) ec64359_4088_1_391 ec64359_4088_1_180 ec64359_4088_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_594 ec64359_4088_1_109 ec64359_4088_1_123 (nat_lit 2) (ec64359_4088_1_590 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec64359_4088_1_1238)) (ec64359_4088_1_592 ec64359_4088_1_20 ec64359_4088_1_391 ec64359_4088_1_262 ec64359_4088_1_591) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_4088_1_391 ec64359_4088_1_109 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

private theorem ec64359_4088_1_1933 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_54 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_400 (ec64359_4088_1_54 q) ec64359_4088_1_1927 (ec64359_4088_1_105 q (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_ge q p))

private theorem ec64359_4088_1_2119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_565 (ec64359_4088_1_1847 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_565 (ec64359_4088_1_877 q p P) (ec64359_4088_1_1847 q p P) (ec64359_4088_1_1882 q p P)

private theorem ec64359_4088_1_2131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_555 (ec64359_4088_1_1836 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_555 (ec64359_4088_1_561 q p) (ec64359_4088_1_1836 q p P) (ec64359_4088_1_2119 q p P)

private theorem ec64359_4088_1_2140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_544 (ec64359_4088_1_1776 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_544 (ec64359_4088_1_1205 q p P) (ec64359_4088_1_1776 q p) (ec64359_4088_1_2131 q p P)

private theorem ec64359_4088_1_2141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_529 (ec64359_4088_1_1770 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_529 ec64359_4088_1_57 (ec64359_4088_1_1770 q p) (ec64359_4088_1_2140 q p P)

private theorem ec64359_4088_1_2145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_511 (ec64359_4088_1_1755 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_511 ec64359_4088_1_51 (ec64359_4088_1_1755 q p) (ec64359_4088_1_2141 q p P)

private theorem ec64359_4088_1_2154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_490 (ec64359_4088_1_1744 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_490 ec64359_4088_1_50 (ec64359_4088_1_1744 q p) (ec64359_4088_1_2145 q p P)

private theorem ec64359_4088_1_2175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_478 (ec64359_4088_1_1717 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_478 (ec64359_4088_1_416 q p) (ec64359_4088_1_1717 q p) (ec64359_4088_1_2154 q p P)

private theorem ec64359_4088_1_2203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_577 ec64359_4088_1_456) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1880 q p P ec64359_4088_1_456 ec64359_4088_1_53 (ec64359_4088_1_1706 q p) (ec64359_4088_1_2175 q p P)

private theorem ec64359_4088_1_2204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_456 (ec64359_4088_1_1706 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_456 ec64359_4088_1_53 (ec64359_4088_1_1706 q p) (ec64359_4088_1_2175 q p P)

private theorem ec64359_4088_1_2217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_435 (ec64359_4088_1_1687 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_435 ec64359_4088_1_56 (ec64359_4088_1_1687 q p) (ec64359_4088_1_2204 q p P)

private theorem ec64359_4088_1_2231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_413 (ec64359_4088_1_1650 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_413 (ec64359_4088_1_450 q p) (ec64359_4088_1_1650 q p) (ec64359_4088_1_2217 q p P)

private theorem ec64359_4088_1_2249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_378 (ec64359_4088_1_1614 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_378 (ec64359_4088_1_524 q) (ec64359_4088_1_1614 q p) (ec64359_4088_1_2231 q p P)

private theorem ec64359_4088_1_2250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (ec64359_4088_1_524 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_577 ec64359_4088_1_378) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1884 q p P ec64359_4088_1_378 (ec64359_4088_1_524 q) (ec64359_4088_1_1614 q p) (ec64359_4088_1_2231 q p P)

private theorem ec64359_4088_1_2251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_524 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_577 ec64359_4088_1_378) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1880 q p P ec64359_4088_1_378 (ec64359_4088_1_524 q) (ec64359_4088_1_1614 q p) (ec64359_4088_1_2231 q p P)

private theorem ec64359_4088_1_2257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_847 → @LE.le Real Real.instLE (ec64359_4088_1_524 q) (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_872 ec64359_4088_1_847) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1889 q p P (ec64359_4088_1_524 q) (ec64359_4088_1_72 q p) ec64359_4088_1_872 ec64359_4088_1_847 (ec64359_4088_1_2251 q p P)

private theorem ec64359_4088_1_2258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_577 ec64359_4088_1_360) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1884 q p P ec64359_4088_1_360 (ec64359_4088_1_72 q p) (ec64359_4088_1_1604 q p) (ec64359_4088_1_2249 q p P)

private theorem ec64359_4088_1_2259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_360 (ec64359_4088_1_1604 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_360 (ec64359_4088_1_72 q p) (ec64359_4088_1_1604 q p) (ec64359_4088_1_2249 q p P)

private theorem ec64359_4088_1_2279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_104 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_577 ec64359_4088_1_353) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1880 q p P ec64359_4088_1_353 (ec64359_4088_1_104 q) (ec64359_4088_1_1575 q p) (ec64359_4088_1_2259 q p P)

private theorem ec64359_4088_1_2300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_53) ec64359_4088_1_913 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_104 q) ec64359_4088_1_53)) (Nat.add ec64359_4088_1_802 ec64359_4088_1_913) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1885 q p P (ec64359_4088_1_104 q) ec64359_4088_1_53 ec64359_4088_1_802 ec64359_4088_1_913 (ec64359_4088_1_2279 q p P)

private theorem ec64359_4088_1_2531 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_104 q) ec64359_4088_1_53)) (Nat.add ec64359_4088_1_802 ec64359_4088_1_913) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2300 q p P (ec64359_4088_1_2203 q p P)

private theorem ec64359_4088_1_2552 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (ec64359_4088_1_524 q) ec64359_4088_1_869 → @Eq Real (ec64359_4088_1_524 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_104 q) ec64359_4088_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_1282 ec64359_4088_1_869) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1892 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_104 q) ec64359_4088_1_53) (ec64359_4088_1_524 q) ec64359_4088_1_1282 ec64359_4088_1_869 (ec64359_4088_1_2531 q p P)

private theorem ec64359_4088_1_2585 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_524 q) (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_872 ec64359_4088_1_847) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2257 q p P (ec64359_4088_1_2258 q p P)

private theorem ec64359_4088_1_2607 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_872 ec64359_4088_1_847) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2585 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_501 q) (ec64359_4088_1_45 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_bound q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec64359_4088_1_76 (ec64359_4088_1_612 q) (Nat.add ec64359_4088_1_277 ec64359_4088_1_388) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_501 q) (nat_lit 0) (ec64359_4088_1_101 ec64359_4088_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_712 q)) (ec64359_4088_1_716 q ec64359_4088_1_7 (ec64359_4088_1_501 q) (ec64359_4088_1_195 q) (ec64359_4088_1_709 q)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_712 q) ec64359_4088_1_277 ec64359_4088_1_388 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_712 q) ec64359_4088_1_205 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_712 q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_54 q) (nat_lit 0) ec64359_4088_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_712 q)) (ec64359_4088_1_703 q (nat_lit 1) (ec64359_4088_1_54 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec64359_4088_1_1360 q)) (ec64359_4088_1_1933 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_712 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec64359_4088_1_54 q)) (ec64359_4088_1_501 q) ec64359_4088_1_171 ec64359_4088_1_192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_712 q) (ec64359_4088_1_54 q) ec64359_4088_1_119 (nat_lit 100) (ec64359_4088_1_716 q (nat_lit 1) (ec64359_4088_1_54 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec64359_4088_1_1360 q))) (ec64359_4088_1_703 q ec64359_4088_1_7 (ec64359_4088_1_501 q) (ec64359_4088_1_195 q) (ec64359_4088_1_709 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec64359_4088_1_501 q) (ec64359_4088_1_54 q) Bool.false (nat_lit 100) (nat_lit 0) (ec64359_4088_1_499 q))))))

private theorem ec64359_4088_1_2624 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.mul (Nat.succ (nat_lit 127)) ec64359_4088_1_1272) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1888 q p P ec64359_4088_1_1272 Bool.false (nat_lit 127) (ec64359_4088_1_2607 q p P)

private theorem ec64359_4088_1_2643 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) ec64359_4088_1_1578 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_1278 ec64359_4088_1_1578) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1893 q p P ec64359_4088_1_1278 ec64359_4088_1_1578 Bool.false Bool.false (ec64359_4088_1_2624 q p P)

private theorem ec64359_4088_1_2830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_524 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_104 q) ec64359_4088_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_1282 ec64359_4088_1_869) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2552 q p P (ec64359_4088_1_2250 q p P)

private theorem ec64359_4088_1_2866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_1282 ec64359_4088_1_869) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2830 q p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec64359_4088_1_501 q) (ec64359_4088_1_54 q) Bool.false (nat_lit 100) (nat_lit 1) (ec64359_4088_1_499 q) (@Eq.refl Bool Bool.true)).1 (ec64359_4088_1_1933 q p))

private theorem ec64359_4088_1_2876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.mul (Nat.succ (nat_lit 127)) ec64359_4088_1_1571) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1888 q p P ec64359_4088_1_1571 Bool.false (nat_lit 127) (ec64359_4088_1_2866 q p P)

private theorem ec64359_4088_1_3369 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_1278 ec64359_4088_1_1578) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2643 q p P (ec64359_4088_1_2876 q p P)

private theorem ec64359_4088_1_3393_q846_oai :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) ec64359_4088_1_1777 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_1668 ec64359_4088_1_1777) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1893 q p P ec64359_4088_1_1668 ec64359_4088_1_1777 Bool.false Bool.false (ec64359_4088_1_3369 q p P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3393_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3393_q846_oai
