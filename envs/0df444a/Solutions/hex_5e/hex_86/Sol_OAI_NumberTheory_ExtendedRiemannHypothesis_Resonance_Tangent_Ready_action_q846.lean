-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready.action_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:47:49.034682+00:00
-- url     : https://prove2.me/submissions/1f6ec8ee-4871-49a7-9b69-859926463a66

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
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
import Mathlib.Analysis.Normed.Module.TransferInstance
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
import Definitions.hex_c6.hex_3d.Def_OAIQ846ER039
import Definitions.hex_ba.hex_c3.Def_OAIQ846ER041
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042
import Theorems.hex_72.hex_28.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_Tight_action_q846
import Theorems.hex_1c.hex_31.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ctrl_add_buffer_q846
import Theorems.hex_69.hex_c0.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_buffer_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_Depth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Depth calculus for radial probes

Interface to the depth rules of ERH, ch. 14 (radial probes),
Definition `t:probe-def`. We expose an *algebra model* rather than a
derivation language:

* Splitting is internal to this algebra; no need to keep track of
  successive algebra extensions.
* We require splits only of genuine signals. This suffices here.
* A depth bound passed to the API can be an arbitrary function (not
  necessarily PL or nonnegative). In the semantics we implement,
  realizing `Has x f` to precision ε uses a PL witness dominating
  `f` and 0 up to ε (or the realized signal is zero). This
  allows, e.g., using crude, discontinuous lower bounds in the infimal
  convolution rule.

See the probe-cost interface and its implementation for how this is tied
to actual pressure and finite priced tensors.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

namespace Depth

variable {q : ℕ} {E : Type} {d : Depth q E}

variable {x y : d.A} {f g h : Plane → ℝ}

namespace Has

theorem add_same (v : d.Has x f) (w : d.Has y f) : d.Has (x + y) f := by
  simpa only [min_self] using v.add w

end Has

theorem sum {i : Type*} {s : Finset i} {x : i → d.A}
    (h : ∀ a ∈ s, d.Has (x a) f) : d.Has (∑ a ∈ s, x a) f :=
  Finset.sum_induction x (d.Has · f) (fun _ _ ↦ Has.add_same) (d.zero f) h

end Depth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Sig
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vectors and the controller operation

The pulse starts from one vector of independent lane signals and uses a
controlled permutation of the lanes at every multiplication stage.
`scramble` acts on the actual signals; `permEntry` gives its decomposition
into sums and products. After extending scalars (for the symbolic splits in
the tangent argument) it acts as the ring automorphism `scrambleOver`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {n : ℕ} {E R S : Type}

variable [CommRing R] [CommRing S]

variable (π : E → Equiv.Perm (Fin n))

theorem scramble_apply_eq_sum (x : Sig n E R) (i : Fin n) :
    scramble π x i = ∑ j, permEntry R π i j * x j := by
  funext e
  simp [scramble, permEntry, ite_mul]

variable (R)

variable {R}
variable (φ : (E → R) →+* S)

theorem scrambleOver_apply (x : Fin n → S) (i : Fin n) :
    scrambleOver φ π x i = ∑ j, φ (permEntry R π i j) * x j := by rfl

/-- Controller action is compatible with `φ`, applied pointwise. -/
theorem map_scramble (x : Sig n E R) :
    φ.compLeft (Fin n) (scramble π x) =
      scrambleOver φ π (φ.compLeft (Fin n) x) := by
  funext i
  simp [scrambleOver_apply, scramble_apply_eq_sum]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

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

/-! ### The degree-zero controller -/

private theorem ec95076_10212_1_8 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_10212_1_23 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_4 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_4 q p) → @LE.le Real Real.instLE (ec95076_10212_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_10212_1_4 q p)

private theorem ec95076_10212_1_56 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) ec95076_10212_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) ec95076_10212_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_10212_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_4 q p) → @LE.le Real Real.instLE (ec95076_10212_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) ec95076_10212_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_10212_1_23 q p ec95076_10212_1_16 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_10212_1_57 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_4 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) ec95076_10212_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) ec95076_10212_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_10212_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_4 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_4 q p) → @LE.le Real Real.instLE (ec95076_10212_1_4 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_10212_1_4 q p) ec95076_10212_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_10212_1_23 q p ec95076_10212_1_21 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_10212_1_73 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_10212_1_64 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_64 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_64 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_10212_1_64 q p))) (And (@LT.lt Real Real.instLT (ec95076_10212_1_64 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_10212_1_64 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_64 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_10212_1_64 q p))) (@LE.le Real Real.instLE (ec95076_10212_1_64 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_10212_1_64 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_10212_1_64 q p)

private theorem ec95076_10212_1_81 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_10212_1_62 ec95076_10212_1_20) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_10212_1_20) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_10212_1_20) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_10212_1_62 ec95076_10212_1_20 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_10212_1_122 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec95076_10212_1_25 (@Max.max Real Real.instMax (ec95076_10212_1_106 P) ec95076_10212_1_25) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec95076_10212_1_106 P) ec95076_10212_1_25).2.1

private theorem ec95076_10212_1_132 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119

private theorem ec95076_10212_1_134 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119 ec95076_10212_1_22 ec95076_10212_1_119 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119

private theorem ec95076_10212_1_139 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119

private theorem ec95076_10212_1_142 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec95076_10212_1_6 (ec95076_10212_1_137 P) ec95076_10212_1_6 (ec95076_10212_1_137 P) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4) ec95076_10212_1_6 (ec95076_10212_1_137 P)

private theorem ec95076_10212_1_144 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_143 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_10212_1_143 P)

private theorem ec95076_10212_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LT.lt Real Real.instLT (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LE.le Real Real.instLE (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LE.le Real Real.instLE (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LE.le Real Real.instLE (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_66 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_164 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_66 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_164 P)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)

private theorem ec95076_10212_1_189 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119 ec95076_10212_1_7 ec95076_10212_1_45 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119 ec95076_10212_1_7 ec95076_10212_1_91 ec95076_10212_1_45 ec95076_10212_1_134

private theorem ec95076_10212_1_197 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_29 d) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)

private theorem ec95076_10212_1_199 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_29 d) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)

private theorem ec95076_10212_1_200 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) ec95076_10212_1_29 (ec95076_10212_1_194 P) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)

private theorem ec95076_10212_1_201 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) d t :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)

private theorem ec95076_10212_1_202 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_198 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_10212_1_198 P)

private theorem ec95076_10212_1_203 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_198 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_10212_1_198 P)

private theorem ec95076_10212_1_204 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_198 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_198 P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_198 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_10212_1_198 P)

private theorem ec95076_10212_1_205 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_198 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_198 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_198 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_10212_1_198 P)

private theorem ec95076_10212_1_218 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_10212_1_164 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_29 ec95076_10212_1_19) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_199 P ec95076_10212_1_19 (ec95076_10212_1_164 P) (ec95076_10212_1_168 P) (ec95076_10212_1_200 P)

private theorem ec95076_10212_1_219 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) ec95076_10212_1_19 (ec95076_10212_1_168 P) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_201 P ec95076_10212_1_19 (ec95076_10212_1_164 P) (ec95076_10212_1_168 P) (ec95076_10212_1_200 P)

private theorem ec95076_10212_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)

private theorem ec95076_10212_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)

private theorem ec95076_10212_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)

private theorem ec95076_10212_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 59051088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 59051088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59051088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)

private theorem ec95076_10212_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_10212_1_223 q p P)

private theorem ec95076_10212_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (ec95076_10212_1_18 q p) ec95076_10212_1_126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec95076_10212_1_18 q p)) (Nat.mul n ec95076_10212_1_126) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_227 q p P (ec95076_10212_1_18 q p) ec95076_10212_1_126

private theorem ec95076_10212_1_238 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)) (ec95076_10212_1_108 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_29 ec95076_10212_1_1) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_197 P ec95076_10212_1_1 (ec95076_10212_1_108 P) (ec95076_10212_1_138 P) (ec95076_10212_1_219 P)

private theorem ec95076_10212_1_239 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) ec95076_10212_1_1 (ec95076_10212_1_138 P) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_201 P ec95076_10212_1_1 (ec95076_10212_1_108 P) (ec95076_10212_1_138 P) (ec95076_10212_1_219 P)

private theorem ec95076_10212_1_240 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P)) (ec95076_10212_1_123 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_29 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_197 P (nat_lit 1) (ec95076_10212_1_123 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_10212_1_239 P)

private theorem ec95076_10212_1_241 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_10212_1_91 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_10212_1_22 ec95076_10212_1_119 (Nat.add ec95076_10212_1_51 ec95076_10212_1_63) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_10212_1_91 (nat_lit 0) (ec95076_10212_1_24 ec95076_10212_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_10212_1_135) (ec95076_10212_1_139 ec95076_10212_1_7 ec95076_10212_1_91 ec95076_10212_1_45 ec95076_10212_1_134) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_10212_1_135 ec95076_10212_1_51 ec95076_10212_1_63 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_10212_1_135 ec95076_10212_1_37 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_10212_1_135 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_10212_1_28 (nat_lit 0) ec95076_10212_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_10212_1_135) (ec95076_10212_1_132 (nat_lit 1) ec95076_10212_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_10212_1_189) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_10212_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_10212_1_28) ec95076_10212_1_91 ec95076_10212_1_40 ec95076_10212_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_10212_1_135 ec95076_10212_1_28 ec95076_10212_1_32 (nat_lit 10000) (ec95076_10212_1_139 (nat_lit 1) ec95076_10212_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_10212_1_189)) (ec95076_10212_1_132 ec95076_10212_1_7 ec95076_10212_1_91 ec95076_10212_1_45 ec95076_10212_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_10212_1_91 ec95076_10212_1_28 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_10212_1_81)))

private theorem ec95076_10212_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_10212_1_4 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_10212_1_91 (ec95076_10212_1_4 q p) ec95076_10212_1_241 (ec95076_10212_1_8 q p)

private theorem ec95076_10212_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_10212_1_64 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_10212_1_73 q p).2.1 ((ec95076_10212_1_57 q p).1 (ec95076_10212_1_242 q p))

private theorem ec95076_10212_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_80 (ec95076_10212_1_217 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_80 (ec95076_10212_1_114 P) (ec95076_10212_1_217 q p P) (ec95076_10212_1_224 q p P)

private theorem ec95076_10212_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_79 (ec95076_10212_1_216 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_79 (ec95076_10212_1_74 q p) (ec95076_10212_1_216 q p P) (ec95076_10212_1_244 q p P)

private theorem ec95076_10212_1_246 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_198 P) (Nat.add ec95076_10212_1_69 ec95076_10212_1_54) Bool.false :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_10212_1_198 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_10212_1_108 P) (ec95076_10212_1_123 P)) (ec95076_10212_1_164 P) ec95076_10212_1_69 ec95076_10212_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_10212_1_198 P) (ec95076_10212_1_108 P) (ec95076_10212_1_123 P) ec95076_10212_1_44 ec95076_10212_1_38 (ec95076_10212_1_199 P ec95076_10212_1_1 (ec95076_10212_1_108 P) (ec95076_10212_1_138 P) (ec95076_10212_1_219 P)) (ec95076_10212_1_199 P (nat_lit 1) (ec95076_10212_1_123 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_10212_1_239 P))) (ec95076_10212_1_197 P ec95076_10212_1_19 (ec95076_10212_1_164 P) (ec95076_10212_1_168 P) (ec95076_10212_1_200 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec95076_10212_1_108 P) (ec95076_10212_1_123 P))

private theorem ec95076_10212_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_77 (ec95076_10212_1_215 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_77 (ec95076_10212_1_78 q p) (ec95076_10212_1_215 q p P) (ec95076_10212_1_245 q p P)

private theorem ec95076_10212_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (ec95076_10212_1_18 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 ec95076_10212_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P ec95076_10212_1_75 (ec95076_10212_1_18 q p) (ec95076_10212_1_214 q p P) (ec95076_10212_1_247 q p P)

private theorem ec95076_10212_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_75 (ec95076_10212_1_214 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_75 (ec95076_10212_1_18 q p) (ec95076_10212_1_214 q p P) (ec95076_10212_1_247 q p P)

private theorem ec95076_10212_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_70 (ec95076_10212_1_212 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_70 (ec95076_10212_1_72 q p) (ec95076_10212_1_212 q p P) (ec95076_10212_1_249 q p P)

private theorem ec95076_10212_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_61 (ec95076_10212_1_209 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_61 (ec95076_10212_1_165 P) (ec95076_10212_1_209 q p P) (ec95076_10212_1_250 q p P)

private theorem ec95076_10212_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_60 (ec95076_10212_1_207 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_60 (ec95076_10212_1_71 q p) (ec95076_10212_1_207 q p P) (ec95076_10212_1_251 q p P)

private theorem ec95076_10212_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_10212_1_78 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_10212_1_74 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_133 ec95076_10212_1_131) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_231 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_10212_1_74 q p)) (ec95076_10212_1_78 q p) ec95076_10212_1_133 ec95076_10212_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_10212_1_223 q p P) (ec95076_10212_1_74 q p) ec95076_10212_1_133 (ec95076_10212_1_222 q p P ec95076_10212_1_79 (ec95076_10212_1_74 q p) (ec95076_10212_1_216 q p P) (ec95076_10212_1_244 q p P))) (ec95076_10212_1_222 q p P ec95076_10212_1_77 (ec95076_10212_1_78 q p) (ec95076_10212_1_215 q p P) (ec95076_10212_1_245 q p P))

private theorem ec95076_10212_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_133 ec95076_10212_1_131) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_253 q p P (ec95076_10212_1_73 q p).1

private theorem ec95076_10212_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_10212_1_165 P)) ec95076_10212_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_10212_1_71 q p) (ec95076_10212_1_165 P))) (Nat.add ec95076_10212_1_116 ec95076_10212_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_230 q p P (ec95076_10212_1_71 q p) (ec95076_10212_1_165 P) ec95076_10212_1_116 ec95076_10212_1_117 (ec95076_10212_1_225 q p P ec95076_10212_1_60 (ec95076_10212_1_71 q p) (ec95076_10212_1_207 q p P) (ec95076_10212_1_251 q p P))

private theorem ec95076_10212_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_10212_1_185 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 ec95076_10212_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_225 q p P ec95076_10212_1_59 (ec95076_10212_1_185 q p P) ec95076_10212_1_186 (ec95076_10212_1_252 q p P)

private theorem ec95076_10212_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_59 ec95076_10212_1_186 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_59 (ec95076_10212_1_185 q p P) ec95076_10212_1_186 (ec95076_10212_1_252 q p P)

private theorem ec95076_10212_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (ec95076_10212_1_185 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 ec95076_10212_1_59) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P ec95076_10212_1_59 (ec95076_10212_1_185 q p P) ec95076_10212_1_186 (ec95076_10212_1_252 q p P)

private theorem ec95076_10212_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_10212_1_174) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_174 Bool.false (nat_lit 63) (ec95076_10212_1_254 q p P)

private theorem ec95076_10212_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_10212_1_74 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_10212_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_136 ec95076_10212_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_233 q p P (ec95076_10212_1_74 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_10212_1_18 q p)) ec95076_10212_1_136 ec95076_10212_1_127 (ec95076_10212_1_225 q p P ec95076_10212_1_79 (ec95076_10212_1_74 q p) (ec95076_10212_1_216 q p P) (ec95076_10212_1_244 q p P)) (ec95076_10212_1_236 q p P (nat_lit 15) (ec95076_10212_1_248 q p P))

private theorem ec95076_10212_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_136 ec95076_10212_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_260 q p P (ec95076_10212_1_57 q p).2.1

private theorem ec95076_10212_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_52 ec95076_10212_1_180 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_52 ec95076_10212_1_9 ec95076_10212_1_180 (ec95076_10212_1_257 q p P)

private theorem ec95076_10212_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) ec95076_10212_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 ec95076_10212_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P ec95076_10212_1_52 ec95076_10212_1_9 ec95076_10212_1_180 (ec95076_10212_1_257 q p P)

private theorem ec95076_10212_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10212_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 ec95076_10212_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_225 q p P ec95076_10212_1_52 ec95076_10212_1_9 ec95076_10212_1_180 (ec95076_10212_1_257 q p P)

private theorem ec95076_10212_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (ec95076_10212_1_72 q p) ec95076_10212_1_121 → @LT.lt Real Real.instLT (ec95076_10212_1_185 q p P) (ec95076_10212_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_112 ec95076_10212_1_121) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_234 q p P (ec95076_10212_1_185 q p P) (ec95076_10212_1_72 q p) ec95076_10212_1_112 ec95076_10212_1_121 (ec95076_10212_1_256 q p P)

private theorem ec95076_10212_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec95076_10212_1_114 P) (ec95076_10212_1_165 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_141 ec95076_10212_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_229 q p P (ec95076_10212_1_114 P) (ec95076_10212_1_165 P) ec95076_10212_1_141 ec95076_10212_1_118 (ec95076_10212_1_225 q p P ec95076_10212_1_80 (ec95076_10212_1_114 P) (ec95076_10212_1_217 q p P) (ec95076_10212_1_224 q p P)) (ec95076_10212_1_222 q p P ec95076_10212_1_61 (ec95076_10212_1_165 P) (ec95076_10212_1_209 q p P) (ec95076_10212_1_250 q p P))

private theorem ec95076_10212_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_167 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_176 ec95076_10212_1_167) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_176 ec95076_10212_1_167 Bool.false Bool.false (ec95076_10212_1_259 q p P)

private theorem ec95076_10212_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_10212_1_173) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_173 Bool.false (nat_lit 63) (ec95076_10212_1_261 q p P)

private theorem ec95076_10212_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10212_1_9)) (Nat.mul (nat_lit 4) ec95076_10212_1_107) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_228 q p P ec95076_10212_1_9 ec95076_10212_1_107 (nat_lit 4) (ec95076_10212_1_264 q p P)

private theorem ec95076_10212_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_10212_1_9) (Nat.mul (nat_lit 256) ec95076_10212_1_105) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_227 q p P ec95076_10212_1_9 ec95076_10212_1_105 (nat_lit 256) (ec95076_10212_1_263 q p P)

private theorem ec95076_10212_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_48 ec95076_10212_1_166 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_48 ec95076_10212_1_10 ec95076_10212_1_166 (ec95076_10212_1_262 q p P)

private theorem ec95076_10212_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10212_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 ec95076_10212_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_225 q p P ec95076_10212_1_48 ec95076_10212_1_10 ec95076_10212_1_166 (ec95076_10212_1_262 q p P)

private theorem ec95076_10212_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) ec95076_10212_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 ec95076_10212_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P ec95076_10212_1_48 ec95076_10212_1_10 ec95076_10212_1_166 (ec95076_10212_1_262 q p P)

private theorem ec95076_10212_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) ec95076_10212_1_10 ec95076_10212_1_104 → @Eq Real ec95076_10212_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10212_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_109 ec95076_10212_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_231 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10212_1_9) ec95076_10212_1_10 ec95076_10212_1_109 ec95076_10212_1_104 (ec95076_10212_1_269 q p P)

private theorem ec95076_10212_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_177 ec95076_10212_1_150) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_177 ec95076_10212_1_150 Bool.false Bool.false (ec95076_10212_1_268 q p P)

private theorem ec95076_10212_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_41 ec95076_10212_1_158 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_41 ec95076_10212_1_12 ec95076_10212_1_158 (ec95076_10212_1_271 q p P)

private theorem ec95076_10212_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) ec95076_10212_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 ec95076_10212_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P ec95076_10212_1_41 ec95076_10212_1_12 ec95076_10212_1_158 (ec95076_10212_1_271 q p P)

private theorem ec95076_10212_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10212_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 ec95076_10212_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_225 q p P ec95076_10212_1_41 ec95076_10212_1_12 ec95076_10212_1_158 (ec95076_10212_1_271 q p P)

private theorem ec95076_10212_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10212_1_12)) (Nat.mul (nat_lit 4) ec95076_10212_1_100) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_228 q p P ec95076_10212_1_12 ec95076_10212_1_100 (nat_lit 4) (ec95076_10212_1_278 q p P)

private theorem ec95076_10212_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_31 ec95076_10212_1_151 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_31 ec95076_10212_1_11 ec95076_10212_1_151 (ec95076_10212_1_276 q p P)

private theorem ec95076_10212_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10212_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 ec95076_10212_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_225 q p P ec95076_10212_1_31 ec95076_10212_1_11 ec95076_10212_1_151 (ec95076_10212_1_276 q p P)

private theorem ec95076_10212_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) ec95076_10212_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 ec95076_10212_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P ec95076_10212_1_31 ec95076_10212_1_11 ec95076_10212_1_151 (ec95076_10212_1_276 q p P)

private theorem ec95076_10212_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10212_1_10) ec95076_10212_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_10212_1_27 ec95076_10212_1_10)) (Nat.add ec95076_10212_1_103 ec95076_10212_1_102) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_230 q p P ec95076_10212_1_27 ec95076_10212_1_10 ec95076_10212_1_103 ec95076_10212_1_102 (ec95076_10212_1_279 q p P)

private theorem ec95076_10212_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) ec95076_10212_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 ec95076_10212_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P ec95076_10212_1_15 ec95076_10212_1_96 ec95076_10212_1_95 (ec95076_10212_1_280 q p P)

private theorem ec95076_10212_1_285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10212_1_96) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 ec95076_10212_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_225 q p P ec95076_10212_1_15 ec95076_10212_1_96 ec95076_10212_1_95 (ec95076_10212_1_280 q p P)

private theorem ec95076_10212_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_15 ec95076_10212_1_95 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_15 ec95076_10212_1_96 ec95076_10212_1_95 (ec95076_10212_1_280 q p P)

private theorem ec95076_10212_1_287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) ec95076_10212_1_96 ec95076_10212_1_94 → @Eq Real ec95076_10212_1_96 ec95076_10212_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_98 ec95076_10212_1_94) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_231 q p P ec95076_10212_1_11 ec95076_10212_1_96 ec95076_10212_1_98 ec95076_10212_1_94 (ec95076_10212_1_281 q p P)

private theorem ec95076_10212_1_288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_10212_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_10212_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_120 ec95076_10212_1_128) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_233 q p P (ec95076_10212_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec95076_10212_1_18 q p)) ec95076_10212_1_120 ec95076_10212_1_128 (ec95076_10212_1_225 q p P ec95076_10212_1_70 (ec95076_10212_1_72 q p) (ec95076_10212_1_212 q p P) (ec95076_10212_1_249 q p P)) (ec95076_10212_1_236 q p P (nat_lit 4) (ec95076_10212_1_248 q p P))

private theorem ec95076_10212_1_289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_120 ec95076_10212_1_128) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_288 q p P (ec95076_10212_1_23 q p ec95076_10212_1_20 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec95076_10212_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10212_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 ec95076_10212_1_5) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_225 q p P ec95076_10212_1_5 ec95076_10212_1_67 ec95076_10212_1_47 (ec95076_10212_1_286 q p P)

private theorem ec95076_10212_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) ec95076_10212_1_5 ec95076_10212_1_47 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_226 q p P ec95076_10212_1_5 ec95076_10212_1_67 ec95076_10212_1_47 (ec95076_10212_1_286 q p P)

private theorem ec95076_10212_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) ec95076_10212_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 ec95076_10212_1_5) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P ec95076_10212_1_5 ec95076_10212_1_67 ec95076_10212_1_47 (ec95076_10212_1_286 q p P)

private theorem ec95076_10212_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (ec95076_10212_1_18 q p) ec95076_10212_1_126 → @LE.le Real Real.instLE ec95076_10212_1_96 (ec95076_10212_1_18 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_92 ec95076_10212_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_229 q p P ec95076_10212_1_96 (ec95076_10212_1_18 q p) ec95076_10212_1_92 ec95076_10212_1_126 (ec95076_10212_1_285 q p P)

private theorem ec95076_10212_1_294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_10212_1_169) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_169 Bool.false (nat_lit 63) (ec95076_10212_1_289 q p P)

private theorem ec95076_10212_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10212_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_225 q p P (nat_lit 1) ec95076_10212_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59051088)) (ec95076_10212_1_291 q p P)

private theorem ec95076_10212_1_296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P)) ec95076_10212_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_222 q p P (nat_lit 1) ec95076_10212_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59051088)) (ec95076_10212_1_291 q p P)

private theorem ec95076_10212_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_10212_1_67)) (Nat.mul (nat_lit 594) ec95076_10212_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_228 q p P ec95076_10212_1_67 ec95076_10212_1_88 (nat_lit 594) (ec95076_10212_1_290 q p P)

private theorem ec95076_10212_1_298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) ec95076_10212_1_12 ec95076_10212_1_101 → @Eq Real ec95076_10212_1_12 ec95076_10212_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_88 ec95076_10212_1_101) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_231 q p P ec95076_10212_1_67 ec95076_10212_1_12 ec95076_10212_1_88 ec95076_10212_1_101 (ec95076_10212_1_290 q p P)

private theorem ec95076_10212_1_299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) ec95076_10212_1_67 ec95076_10212_1_87 → @Eq Real ec95076_10212_1_67 ec95076_10212_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_85 ec95076_10212_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_231 q p P ec95076_10212_1_28 ec95076_10212_1_67 ec95076_10212_1_85 ec95076_10212_1_87 (ec95076_10212_1_295 q p P)

private theorem ec95076_10212_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_10212_1_9) ec95076_10212_1_111 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_10212_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_10212_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_93 ec95076_10212_1_111) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_229 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_10212_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_10212_1_9) ec95076_10212_1_93 ec95076_10212_1_111 (ec95076_10212_1_297 q p P)

private theorem ec95076_10212_1_301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_10212_1_71 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec95076_10212_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_129 ec95076_10212_1_115) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_231 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec95076_10212_1_18 q p)) (ec95076_10212_1_71 q p) ec95076_10212_1_129 ec95076_10212_1_115 (ec95076_10212_1_228 q p P (ec95076_10212_1_18 q p) ec95076_10212_1_125 (nat_lit 6000) (ec95076_10212_1_225 q p P ec95076_10212_1_75 (ec95076_10212_1_18 q p) (ec95076_10212_1_214 q p P) (ec95076_10212_1_247 q p P))) (ec95076_10212_1_222 q p P ec95076_10212_1_60 (ec95076_10212_1_71 q p) (ec95076_10212_1_207 q p P) (ec95076_10212_1_251 q p P))

private theorem ec95076_10212_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_129 ec95076_10212_1_115) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_301 q p P (ec95076_10212_1_56 q p).2.1

private theorem ec95076_10212_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_10212_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add (nat_lit 0) ec95076_10212_1_86) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_234 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_10212_1_28 (nat_lit 0) ec95076_10212_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_10212_1_223 q p P)) (ec95076_10212_1_296 q p P)

private theorem ec95076_10212_1_304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add (nat_lit 0) ec95076_10212_1_86) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_303 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec95076_10212_1_305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_10212_1_163) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_163 Bool.false (nat_lit 63) (ec95076_10212_1_302 q p P)

private theorem ec95076_10212_1_306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 5083849)) ec95076_10212_1_89) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_89 Bool.true (nat_lit 5083849) (ec95076_10212_1_304 q p P)

private theorem ec95076_10212_1_307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec95076_10212_1_185 q p P) (ec95076_10212_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_112 ec95076_10212_1_121) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_265 q p P (ec95076_10212_1_222 q p P ec95076_10212_1_70 (ec95076_10212_1_72 q p) (ec95076_10212_1_212 q p P) (ec95076_10212_1_249 q p P))

private theorem ec95076_10212_1_308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_10212_1_71 q p) (ec95076_10212_1_165 P))) (Nat.add ec95076_10212_1_116 ec95076_10212_1_117) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_255 q p P (ec95076_10212_1_225 q p P ec95076_10212_1_61 (ec95076_10212_1_165 P) (ec95076_10212_1_209 q p P) (ec95076_10212_1_250 q p P))

private theorem ec95076_10212_1_309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (ec95076_10212_1_185 q p P) ec95076_10212_1_110 → @Eq Real (ec95076_10212_1_185 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_10212_1_71 q p) (ec95076_10212_1_165 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_161 ec95076_10212_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_231 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_10212_1_71 q p) (ec95076_10212_1_165 P)) (ec95076_10212_1_185 q p P) ec95076_10212_1_161 ec95076_10212_1_110 (ec95076_10212_1_308 q p P)

private theorem ec95076_10212_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec95076_10212_1_96 (ec95076_10212_1_18 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_92 ec95076_10212_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_293 q p P (ec95076_10212_1_248 q p P)

private theorem ec95076_10212_1_311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_92 ec95076_10212_1_126) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_310 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_10212_1_91 (ec95076_10212_1_4 q p) (ec95076_10212_1_8 q p) ec95076_10212_1_241)

private theorem ec95076_10212_1_312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 382783)) ec95076_10212_1_156) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_156 Bool.false (nat_lit 382783) (ec95076_10212_1_311 q p P)

private theorem ec95076_10212_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_10212_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_10212_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_109 ec95076_10212_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_274 q p P (ec95076_10212_1_273 q p P)

private theorem ec95076_10212_1_314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_109 ec95076_10212_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_313 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))

private theorem ec95076_10212_1_315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 382783)) ec95076_10212_1_155) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_155 Bool.false (nat_lit 382783) (ec95076_10212_1_314 q p P)

private theorem ec95076_10212_1_316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_10212_1_27 ec95076_10212_1_10)) (Nat.add ec95076_10212_1_103 ec95076_10212_1_102) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_283 q p P (ec95076_10212_1_272 q p P)

private theorem ec95076_10212_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_159 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_157 ec95076_10212_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_157 ec95076_10212_1_159 Bool.false Bool.false (ec95076_10212_1_315 q p P)

private theorem ec95076_10212_1_318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_10212_1_223 q p P) ec95076_10212_1_11 ec95076_10212_1_99 → @Eq Real ec95076_10212_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_10212_1_27 ec95076_10212_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_153 ec95076_10212_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_231 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_10212_1_27 ec95076_10212_1_10) ec95076_10212_1_11 ec95076_10212_1_153 ec95076_10212_1_99 (ec95076_10212_1_316 q p P)

private theorem ec95076_10212_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_10212_1_67) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_10212_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_93 ec95076_10212_1_111) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_300 q p P (ec95076_10212_1_270 q p P)

private theorem ec95076_10212_1_320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_93 ec95076_10212_1_111) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_319 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_10212_1_321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_10212_1_12 ec95076_10212_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_88 ec95076_10212_1_101) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_298 q p P (ec95076_10212_1_277 q p P)

private theorem ec95076_10212_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_88 ec95076_10212_1_101) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_321 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_10212_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_10212_1_96 ec95076_10212_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_98 ec95076_10212_1_94) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_287 q p P (ec95076_10212_1_284 q p P)

private theorem ec95076_10212_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_98 ec95076_10212_1_94) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_323 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_10212_1_91 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_10212_1_81)

private theorem ec95076_10212_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_176 ec95076_10212_1_167) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_267 q p P (ec95076_10212_1_305 q p P)

private theorem ec95076_10212_1_326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 5980)) ec95076_10212_1_152) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_152 Bool.false (nat_lit 5980) (ec95076_10212_1_320 q p P)

private theorem ec95076_10212_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 1531135)) ec95076_10212_1_148) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_148 Bool.false (nat_lit 1531135) (ec95076_10212_1_322 q p P)

private theorem ec95076_10212_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 382783)) ec95076_10212_1_147) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_147 Bool.false (nat_lit 382783) (ec95076_10212_1_324 q p P)

private theorem ec95076_10212_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_10212_1_185 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_10212_1_71 q p) (ec95076_10212_1_165 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_161 ec95076_10212_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_309 q p P (ec95076_10212_1_258 q p P)

private theorem ec95076_10212_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_97 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_154 ec95076_10212_1_97) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_154 ec95076_10212_1_97 Bool.false Bool.true (ec95076_10212_1_326 q p P)

private theorem ec95076_10212_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_196 ec95076_10212_1_192) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_196 ec95076_10212_1_192 Bool.false Bool.false (ec95076_10212_1_325 q p P)

private theorem ec95076_10212_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_10212_1_67 ec95076_10212_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_85 ec95076_10212_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_299 q p P (ec95076_10212_1_292 q p P)

private theorem ec95076_10212_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_85 ec95076_10212_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_332 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_10212_1_67 ec95076_10212_1_28 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec95076_10212_1_334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 5083849)) ec95076_10212_1_145) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_145 Bool.false (nat_lit 5083849) (ec95076_10212_1_333 q p P)

private theorem ec95076_10212_1_335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_171 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_146 ec95076_10212_1_171) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_146 ec95076_10212_1_171 Bool.false Bool.false (ec95076_10212_1_334 q p P)

private theorem ec95076_10212_1_336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_10212_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_10212_1_27 ec95076_10212_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_153 ec95076_10212_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_318 q p P (ec95076_10212_1_282 q p P)

private theorem ec95076_10212_1_337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_153 ec95076_10212_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_336 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec95076_10212_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ (nat_lit 382783)) ec95076_10212_1_181) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P ec95076_10212_1_181 Bool.false (nat_lit 382783) (ec95076_10212_1_337 q p P)

private theorem ec95076_10212_1_339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_177 ec95076_10212_1_150) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_275 q p P (ec95076_10212_1_328 q p P)

private theorem ec95076_10212_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_149 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_183 ec95076_10212_1_149) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_183 ec95076_10212_1_149 Bool.false Bool.false (ec95076_10212_1_338 q p P)

private theorem ec95076_10212_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_154 ec95076_10212_1_97) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_330 q p P (ec95076_10212_1_306 q p P)

private theorem ec95076_10212_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_146 ec95076_10212_1_171) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_335 q p P (ec95076_10212_1_294 q p P)

private theorem ec95076_10212_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_179 ec95076_10212_1_190) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_179 ec95076_10212_1_190 Bool.true Bool.false (ec95076_10212_1_341 q p P)

private theorem ec95076_10212_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_157 ec95076_10212_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_317 q p P (ec95076_10212_1_312 q p P)

private theorem ec95076_10212_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_183 ec95076_10212_1_149) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_340 q p P (ec95076_10212_1_327 q p P)

private theorem ec95076_10212_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_196 ec95076_10212_1_192) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_331 q p P (ec95076_10212_1_339 q p P)

private theorem ec95076_10212_1_347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_191 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_193 ec95076_10212_1_191) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_193 ec95076_10212_1_191 Bool.false Bool.false (ec95076_10212_1_345 q p P)

private theorem ec95076_10212_1_348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_179 ec95076_10212_1_190) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_343 q p P (ec95076_10212_1_342 q p P)

private theorem ec95076_10212_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_211 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_208 ec95076_10212_1_211) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_208 ec95076_10212_1_211 Bool.true Bool.false (ec95076_10212_1_348 q p P)

private theorem ec95076_10212_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_193 ec95076_10212_1_191) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_347 q p P (ec95076_10212_1_344 q p P)

private theorem ec95076_10212_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_213 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_210 ec95076_10212_1_213) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_210 ec95076_10212_1_213 Bool.false Bool.true (ec95076_10212_1_350 q p P)

private theorem ec95076_10212_1_352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_208 ec95076_10212_1_211) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_349 q p P (ec95076_10212_1_346 q p P)

private theorem ec95076_10212_1_353 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) ec95076_10212_1_237 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add ec95076_10212_1_221 ec95076_10212_1_237) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P ec95076_10212_1_221 ec95076_10212_1_237 Bool.true Bool.true (ec95076_10212_1_352 q p P)

private theorem ec95076_10212_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_10212_1_64 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_10212_1_243 q p

private theorem ec95076_10212_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LT.lt Real Real.instLT (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LE.le Real Real.instLE (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_66 q p) → @LE.le Real Real.instLE (ec95076_10212_1_66 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_10212_1_164 P) → @LE.le Real Real.instLE (ec95076_10212_1_164 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_66 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_164 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_66 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_10212_1_164 P)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_182 q p P

private theorem ec95076_10212_1_358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_232 q p P

private theorem ec95076_10212_1_359 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_10212_1_223 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_10212_1_235 q p P

private theorem ec95076_10212_1_360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p)) → @LT.lt Real Real.instLT (ec95076_10212_1_356 q p) (ec95076_10212_1_108 P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_10212_1_108 P) (ec95076_10212_1_356 q p) h

private theorem ec95076_10212_1_361 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_10212_1_108 P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_10212_1_356 q p) (ec95076_10212_1_108 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_10212_1_356 q p) (ec95076_10212_1_355 q p)) (ec95076_10212_1_360 q p P h)

private theorem ec95076_10212_1_362 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_10212_1_66 q p) (ec95076_10212_1_164 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p))) ↦ (ec95076_10212_1_357 q p P).1 ((ec95076_10212_1_56 q p).1 (ec95076_10212_1_242 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) (Nat.add ec95076_10212_1_55 ec95076_10212_1_113) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_10212_1_164 P) (nat_lit 0) ec95076_10212_1_53 (ec95076_10212_1_202 P) (ec95076_10212_1_218 P) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_10212_1_205 P ec95076_10212_1_55 ec95076_10212_1_113 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_10212_1_198 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_10212_1_108 P) (nat_lit 0) ec95076_10212_1_42 (ec95076_10212_1_203 P) (ec95076_10212_1_238 P) (ec95076_10212_1_361 q p P h)) (ec95076_10212_1_205 P ec95076_10212_1_43 ec95076_10212_1_90 Bool.false Bool.false (ec95076_10212_1_204 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_10212_1_123 P) (nat_lit 0) ec95076_10212_1_36 (ec95076_10212_1_203 P) (ec95076_10212_1_240 P) (ec95076_10212_1_122 P)) (ec95076_10212_1_246 P))))

private theorem ec95076_10212_1_363 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ctrl q p P) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Not (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LT.lt Real Real.instLT (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ctrl q p P) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (h_1 : Not (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 59051088) ec95076_10212_1_82 (ec95076_10212_1_220 q p P) (Nat.add ec95076_10212_1_221 ec95076_10212_1_237) (ec95076_10212_1_353 q p P (ec95076_10212_1_351 q p P (ec95076_10212_1_358 q p P ec95076_10212_1_195 ec95076_10212_1_206 Bool.true Bool.false (ec95076_10212_1_358 q p P ec95076_10212_1_178 ec95076_10212_1_162 Bool.true Bool.true (ec95076_10212_1_359 q p P ec95076_10212_1_175 Bool.true (nat_lit 63) (ec95076_10212_1_234 q p P (ec95076_10212_1_354 q p) (ec95076_10212_1_114 P) ec95076_10212_1_130 ec95076_10212_1_140 (ec95076_10212_1_225 q p P ec95076_10212_1_77 (ec95076_10212_1_354 q p) (ec95076_10212_1_215 q p P) (ec95076_10212_1_245 q p P)) (ec95076_10212_1_222 q p P ec95076_10212_1_80 (ec95076_10212_1_114 P) (ec95076_10212_1_217 q p P) (ec95076_10212_1_224 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_10212_1_356 q p) (ec95076_10212_1_108 P) (ec95076_10212_1_360 q p P h_1) (ec95076_10212_1_355 q p)))) (ec95076_10212_1_359 q p P ec95076_10212_1_160 Bool.true (nat_lit 63) (ec95076_10212_1_307 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_10212_1_184 q p P) (ec95076_10212_1_65 q p) h (ec95076_10212_1_362 q p P h_1))))) (ec95076_10212_1_358 q p P ec95076_10212_1_188 ec95076_10212_1_172 Bool.false Bool.false (ec95076_10212_1_359 q p P ec95076_10212_1_187 Bool.false (nat_lit 63) (ec95076_10212_1_329 q p P ((ec95076_10212_1_357 q p P).2.2.2.2.2.2.2.2.2.2.1 (ec95076_10212_1_362 q p P h_1)))) (ec95076_10212_1_359 q p P ec95076_10212_1_170 Bool.false (nat_lit 63) (ec95076_10212_1_266 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec95076_10212_1_108 P) (ec95076_10212_1_164 P) (ec95076_10212_1_361 q p P h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec95076_10212_1_29 (ec95076_10212_1_194 P) (Nat.add ec95076_10212_1_90 ec95076_10212_1_46) (ec95076_10212_1_108 P) (ec95076_10212_1_164 P) ec95076_10212_1_42 ec95076_10212_1_53 (ec95076_10212_1_238 P) (ec95076_10212_1_218 P) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_10212_1_205 P ec95076_10212_1_90 ec95076_10212_1_46 Bool.false Bool.false (ec95076_10212_1_246 P) (ec95076_10212_1_204 P (ec95076_10212_1_124 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_10212_1_36 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_10212_1_198 P) (ec95076_10212_1_123 P) ec95076_10212_1_36 (ec95076_10212_1_240 P)) (ec95076_10212_1_202 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4) ec95076_10212_1_6 (ec95076_10212_1_137 P) (Nat.add (nat_lit 0) ec95076_10212_1_17) (ec95076_10212_1_124 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_6 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4) ec95076_10212_1_6 (ec95076_10212_1_137 P) (nat_lit 1) (ec95076_10212_1_123 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec95076_10212_1_142 P)) (ec95076_10212_1_144 P) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_10212_1_143 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_10212_1_123 P) (nat_lit 0) ec95076_10212_1_17 (ec95076_10212_1_144 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4) ec95076_10212_1_6 (ec95076_10212_1_137 P) (nat_lit 1) (ec95076_10212_1_123 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec95076_10212_1_142 P)) (ec95076_10212_1_122 P))))))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem ctrl_small (h : P ∈ ctrlZone p) : |P 0| ≤ p.w0 := by
  change ctrl p P < _ at h
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec95076_10212_1_108 P) (ec95076_10212_1_76 q p)) (ec95076_10212_1_363 q p P h))

private theorem dev_shift (hi : 1 ≤ i) :
    |l.dev i (P + Q) - l.dev i Q| ≤ |P 0| := by
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [sub_sub_sub_cancel_right, PiLp.add_apply, add_div, add_sub_cancel_right, abs_div,
    Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast hi)

private theorem ec95076_11837_1_7 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_11837_1_17 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_2 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_2 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_2 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_2 q p) → @LE.le Real Real.instLE (ec95076_11837_1_2 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_11837_1_2 q p)

private theorem ec95076_11837_1_49 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_2 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) ec95076_11837_1_23)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) ec95076_11837_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_11837_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_2 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_2 q p) → @LE.le Real Real.instLE (ec95076_11837_1_2 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) ec95076_11837_1_23) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_11837_1_17 q p ec95076_11837_1_23 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_11837_1_50 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_2 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) ec95076_11837_1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) ec95076_11837_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_11837_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_2 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_2 q p) → @LE.le Real Real.instLE (ec95076_11837_1_2 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11837_1_2 q p) ec95076_11837_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_11837_1_17 q p ec95076_11837_1_20 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_11837_1_66 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_11837_1_62 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_62 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_62 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11837_1_62 q p))) (And (@LT.lt Real Real.instLT (ec95076_11837_1_62 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_11837_1_62 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_62 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11837_1_62 q p))) (@LE.le Real Real.instLE (ec95076_11837_1_62 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_11837_1_62 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_11837_1_62 q p)

private theorem ec95076_11837_1_67 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_11837_1_61 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11837_1_61 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_61 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11837_1_61 q p))) (And (@LT.lt Real Real.instLT (ec95076_11837_1_61 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_11837_1_61 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11837_1_61 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11837_1_61 q p))) (@LE.le Real Real.instLE (ec95076_11837_1_61 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_11837_1_61 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_11837_1_61 q p)

private theorem ec95076_11837_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_11837_1_55 ec95076_11837_1_22) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_11837_1_22) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_11837_1_22) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_11837_1_55 ec95076_11837_1_22 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_11837_1_126 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115

private theorem ec95076_11837_1_127 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115 ec95076_11837_1_21 ec95076_11837_1_115 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115

private theorem ec95076_11837_1_128 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115

private theorem ec95076_11837_1_139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_11837_1_71 q p) ec95076_11837_1_69) (ec95076_11837_1_71 q p) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec95076_11837_1_71 q p) ec95076_11837_1_69 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec95076_11837_1_59 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec95076_11837_1_149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_19 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p)

private theorem ec95076_11837_1_150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) ec95076_11837_1_19 (ec95076_11837_1_145 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p)

private theorem ec95076_11837_1_151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_19 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p)

private theorem ec95076_11837_1_182 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115 ec95076_11837_1_5 ec95076_11837_1_42 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115 ec95076_11837_1_5 ec95076_11837_1_85 ec95076_11837_1_42 ec95076_11837_1_127

private theorem ec95076_11837_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) ec95076_11837_1_1 (ec95076_11837_1_123 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) ec95076_11837_1_1 (ec95076_11837_1_71 q p) (ec95076_11837_1_123 q p) (ec95076_11837_1_150 q p)

private theorem ec95076_11837_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)

private theorem ec95076_11837_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)

private theorem ec95076_11837_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_80 (ec95076_11837_1_205 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)

private theorem ec95076_11837_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 481448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 481448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 481448) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)

private theorem ec95076_11837_1_211 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_11837_1_206 q p)

private theorem ec95076_11837_1_224 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11837_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_11837_1_21 ec95076_11837_1_115 (Nat.add ec95076_11837_1_46 ec95076_11837_1_56) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11837_1_85 (nat_lit 0) (ec95076_11837_1_24 ec95076_11837_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_11837_1_129) (ec95076_11837_1_128 ec95076_11837_1_5 ec95076_11837_1_85 ec95076_11837_1_42 ec95076_11837_1_127) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_11837_1_129 ec95076_11837_1_46 ec95076_11837_1_56 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_11837_1_129 ec95076_11837_1_35 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_11837_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11837_1_25 (nat_lit 0) ec95076_11837_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_11837_1_129) (ec95076_11837_1_126 (nat_lit 1) ec95076_11837_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_11837_1_182) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_11837_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_11837_1_25) ec95076_11837_1_85 ec95076_11837_1_36 ec95076_11837_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_11837_1_129 ec95076_11837_1_25 ec95076_11837_1_30 (nat_lit 10000) (ec95076_11837_1_128 (nat_lit 1) ec95076_11837_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_11837_1_182)) (ec95076_11837_1_126 ec95076_11837_1_5 ec95076_11837_1_85 ec95076_11837_1_42 ec95076_11837_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_11837_1_85 ec95076_11837_1_25 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_11837_1_78)))

private theorem ec95076_11837_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_11837_1_2 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11837_1_85 (ec95076_11837_1_2 q p) ec95076_11837_1_224 (ec95076_11837_1_7 q p)

private theorem ec95076_11837_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11837_1_62 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_11837_1_66 q p).2.1 ((ec95076_11837_1_49 q p).1 (ec95076_11837_1_225 q p))

private theorem ec95076_11837_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_79 (ec95076_11837_1_204 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_79 ec95076_11837_1_10 (ec95076_11837_1_204 q p) (ec95076_11837_1_209 q p)

private theorem ec95076_11837_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_77 (ec95076_11837_1_202 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_77 ec95076_11837_1_13 (ec95076_11837_1_202 q p) (ec95076_11837_1_227 q p)

private theorem ec95076_11837_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) ec95076_11837_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 ec95076_11837_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p ec95076_11837_1_77 ec95076_11837_1_13 (ec95076_11837_1_202 q p) (ec95076_11837_1_227 q p)

private theorem ec95076_11837_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_76 (ec95076_11837_1_201 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_76 ec95076_11837_1_11 (ec95076_11837_1_201 q p) (ec95076_11837_1_228 q p)

private theorem ec95076_11837_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_74 (ec95076_11837_1_200 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_74 ec95076_11837_1_9 (ec95076_11837_1_200 q p) (ec95076_11837_1_230 q p)

private theorem ec95076_11837_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_72 (ec95076_11837_1_198 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_72 ec95076_11837_1_12 (ec95076_11837_1_198 q p) (ec95076_11837_1_231 q p)

private theorem ec95076_11837_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_63 (ec95076_11837_1_196 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_63 (ec95076_11837_1_110 q p) (ec95076_11837_1_196 q p) (ec95076_11837_1_232 q p)

private theorem ec95076_11837_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_57 (ec95076_11837_1_192 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_57 (ec95076_11837_1_119 q p) (ec95076_11837_1_192 q p) (ec95076_11837_1_233 q p)

private theorem ec95076_11837_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_53 (ec95076_11837_1_188 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_53 ec95076_11837_1_89 (ec95076_11837_1_188 q p) (ec95076_11837_1_234 q p)

private theorem ec95076_11837_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_51 (ec95076_11837_1_185 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_51 (ec95076_11837_1_16 q p) (ec95076_11837_1_185 q p) (ec95076_11837_1_235 q p)

private theorem ec95076_11837_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (ec95076_11837_1_16 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 ec95076_11837_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p ec95076_11837_1_51 (ec95076_11837_1_16 q p) (ec95076_11837_1_185 q p) (ec95076_11837_1_235 q p)

private theorem ec95076_11837_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_11837_1_172) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_172 Bool.false (nat_lit 255) (ec95076_11837_1_215 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11837_1_13) ec95076_11837_1_9 ec95076_11837_1_133 ec95076_11837_1_130 (ec95076_11837_1_211 q p ec95076_11837_1_13 ec95076_11837_1_133 (ec95076_11837_1_229 q p)) (ec95076_11837_1_208 q p ec95076_11837_1_74 ec95076_11837_1_9 (ec95076_11837_1_200 q p) (ec95076_11837_1_230 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2)))

private theorem ec95076_11837_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_11837_1_16 q p))) (Nat.mul (nat_lit 15) ec95076_11837_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_212 q p (ec95076_11837_1_16 q p) ec95076_11837_1_108 (nat_lit 15) (ec95076_11837_1_207 q p ec95076_11837_1_51 (ec95076_11837_1_16 q p) (ec95076_11837_1_185 q p) (ec95076_11837_1_235 q p))

private theorem ec95076_11837_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11837_1_16 q p)) (Nat.mul (nat_lit 3) ec95076_11837_1_107) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_218 q p (ec95076_11837_1_16 q p) ec95076_11837_1_107 (nat_lit 3) (ec95076_11837_1_237 q p)

private theorem ec95076_11837_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (ec95076_11837_1_68 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 ec95076_11837_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p ec95076_11837_1_48 (ec95076_11837_1_68 q p) (ec95076_11837_1_176 q p) (ec95076_11837_1_236 q p)

private theorem ec95076_11837_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_48 (ec95076_11837_1_176 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_48 (ec95076_11837_1_68 q p) (ec95076_11837_1_176 q p) (ec95076_11837_1_236 q p)

private theorem ec95076_11837_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_68 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_80 ec95076_11837_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_207 q p ec95076_11837_1_48 (ec95076_11837_1_68 q p) (ec95076_11837_1_176 q p) (ec95076_11837_1_236 q p)

private theorem ec95076_11837_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (ec95076_11837_1_68 q p) ec95076_11837_1_104 → @Eq Real (ec95076_11837_1_68 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_11837_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_111 ec95076_11837_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_215 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_11837_1_16 q p)) (ec95076_11837_1_68 q p) ec95076_11837_1_111 ec95076_11837_1_104 (ec95076_11837_1_239 q p)

private theorem ec95076_11837_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (ec95076_11837_1_73 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 ec95076_11837_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p ec95076_11837_1_45 (ec95076_11837_1_73 q p) (ec95076_11837_1_171 q p) (ec95076_11837_1_242 q p)

private theorem ec95076_11837_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_45 (ec95076_11837_1_171 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_45 (ec95076_11837_1_73 q p) (ec95076_11837_1_171 q p) (ec95076_11837_1_242 q p)

private theorem ec95076_11837_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_73 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_80 ec95076_11837_1_45) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_207 q p ec95076_11837_1_45 (ec95076_11837_1_73 q p) (ec95076_11837_1_171 q p) (ec95076_11837_1_242 q p)

private theorem ec95076_11837_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_65 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_80 ec95076_11837_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_207 q p ec95076_11837_1_40 (ec95076_11837_1_65 q p) (ec95076_11837_1_143 q p) (ec95076_11837_1_246 q p)

private theorem ec95076_11837_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_40 (ec95076_11837_1_143 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_40 (ec95076_11837_1_65 q p) (ec95076_11837_1_143 q p) (ec95076_11837_1_246 q p)

private theorem ec95076_11837_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (ec95076_11837_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 ec95076_11837_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p ec95076_11837_1_40 (ec95076_11837_1_65 q p) (ec95076_11837_1_143 q p) (ec95076_11837_1_246 q p)

private theorem ec95076_11837_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) ec95076_11837_1_11 ec95076_11837_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_73 q p) ec95076_11837_1_11) (Nat.add ec95076_11837_1_102 ec95076_11837_1_131) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_11837_1_206 q p) (ec95076_11837_1_73 q p) ec95076_11837_1_11 ec95076_11837_1_102 ec95076_11837_1_131 (ec95076_11837_1_245 q p)

private theorem ec95076_11837_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_68 q p)) ec95076_11837_1_103 → @Eq Real (ec95076_11837_1_73 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_68 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_101 ec95076_11837_1_103) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_220 q p (ec95076_11837_1_73 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_68 q p)) ec95076_11837_1_101 ec95076_11837_1_103 (ec95076_11837_1_247 q p)

private theorem ec95076_11837_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_65 q p))) ec95076_11837_1_99 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_211 q p (ec95076_11837_1_65 q p) ec95076_11837_1_99 (ec95076_11837_1_250 q p)

private theorem ec95076_11837_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_31 ec95076_11837_1_105 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_31 (ec95076_11837_1_75 q p) ec95076_11837_1_105 (ec95076_11837_1_249 q p)

private theorem ec95076_11837_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_75 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_80 ec95076_11837_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_207 q p ec95076_11837_1_31 (ec95076_11837_1_75 q p) ec95076_11837_1_105 (ec95076_11837_1_249 q p)

private theorem ec95076_11837_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (ec95076_11837_1_75 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 ec95076_11837_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p ec95076_11837_1_31 (ec95076_11837_1_75 q p) ec95076_11837_1_105 (ec95076_11837_1_249 q p)

private theorem ec95076_11837_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11837_1_16 q p)) ec95076_11837_1_109 → @Eq Real (ec95076_11837_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11837_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_100 ec95076_11837_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_220 q p (ec95076_11837_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11837_1_16 q p)) ec95076_11837_1_100 ec95076_11837_1_109 (ec95076_11837_1_248 q p)

private theorem ec95076_11837_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11837_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_11837_1_26 ec95076_11837_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_174 ec95076_11837_1_124) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_215 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_11837_1_26 ec95076_11837_1_10) ec95076_11837_1_12 ec95076_11837_1_174 ec95076_11837_1_124 (ec95076_11837_1_217 q p ec95076_11837_1_26 ec95076_11837_1_10 ec95076_11837_1_138 ec95076_11837_1_136 (ec95076_11837_1_212 q p ec95076_11837_1_13 ec95076_11837_1_134 (nat_lit 4) (ec95076_11837_1_207 q p ec95076_11837_1_77 ec95076_11837_1_13 (ec95076_11837_1_202 q p) (ec95076_11837_1_227 q p))) (ec95076_11837_1_207 q p ec95076_11837_1_79 ec95076_11837_1_10 (ec95076_11837_1_204 q p) (ec95076_11837_1_209 q p))) (ec95076_11837_1_208 q p ec95076_11837_1_72 ec95076_11837_1_12 (ec95076_11837_1_198 q p) (ec95076_11837_1_231 q p))

private theorem ec95076_11837_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_174 ec95076_11837_1_124) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_258 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec95076_11837_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_15 ec95076_11837_1_60 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_15 ec95076_11837_1_64 ec95076_11837_1_60 (ec95076_11837_1_254 q p)

private theorem ec95076_11837_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) ec95076_11837_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 ec95076_11837_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p ec95076_11837_1_15 ec95076_11837_1_64 ec95076_11837_1_60 (ec95076_11837_1_254 q p)

private theorem ec95076_11837_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11837_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_80 ec95076_11837_1_15) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_207 q p ec95076_11837_1_15 ec95076_11837_1_64 ec95076_11837_1_60 (ec95076_11837_1_254 q p)

private theorem ec95076_11837_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (ec95076_11837_1_75 q p) ec95076_11837_1_97 → @Eq Real (ec95076_11837_1_75 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_65 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_99 ec95076_11837_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_215 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_65 q p)) (ec95076_11837_1_75 q p) ec95076_11837_1_99 ec95076_11837_1_97 (ec95076_11837_1_253 q p)

private theorem ec95076_11837_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11837_1_9) ec95076_11837_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_75 q p) ec95076_11837_1_9)) (Nat.add ec95076_11837_1_98 ec95076_11837_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_217 q p (ec95076_11837_1_75 q p) ec95076_11837_1_9 ec95076_11837_1_98 ec95076_11837_1_125 (ec95076_11837_1_255 q p)

private theorem ec95076_11837_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 3071)) ec95076_11837_1_183) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_183 Bool.false (nat_lit 3071) (ec95076_11837_1_259 q p)

private theorem ec95076_11837_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) ec95076_11837_1_3 ec95076_11837_1_43 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_210 q p ec95076_11837_1_3 ec95076_11837_1_14 ec95076_11837_1_43 (ec95076_11837_1_260 q p)

private theorem ec95076_11837_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) ec95076_11837_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 ec95076_11837_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p ec95076_11837_1_3 ec95076_11837_1_14 ec95076_11837_1_43 (ec95076_11837_1_260 q p)

private theorem ec95076_11837_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11837_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_80 ec95076_11837_1_3) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_207 q p ec95076_11837_1_3 ec95076_11837_1_14 ec95076_11837_1_43 (ec95076_11837_1_260 q p)

private theorem ec95076_11837_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec95076_11837_1_64) (Nat.mul (nat_lit 406) ec95076_11837_1_91) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_218 q p ec95076_11837_1_64 ec95076_11837_1_91 (nat_lit 406) (ec95076_11837_1_261 q p)

private theorem ec95076_11837_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_11837_1_64)) (Nat.mul (nat_lit 594) ec95076_11837_1_93) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_212 q p ec95076_11837_1_64 ec95076_11837_1_93 (nat_lit 594) (ec95076_11837_1_262 q p)

private theorem ec95076_11837_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) ec95076_11837_1_13 ec95076_11837_1_133 → @Eq Real ec95076_11837_1_13 ec95076_11837_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_93 ec95076_11837_1_133) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_215 q p ec95076_11837_1_64 ec95076_11837_1_13 ec95076_11837_1_93 ec95076_11837_1_133 (ec95076_11837_1_262 q p)

private theorem ec95076_11837_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11837_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_80 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_207 q p (nat_lit 1) ec95076_11837_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 481448)) (ec95076_11837_1_266 q p)

private theorem ec95076_11837_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p)) ec95076_11837_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_80 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_208 q p (nat_lit 1) ec95076_11837_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 481448)) (ec95076_11837_1_266 q p)

private theorem ec95076_11837_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11837_1_14) (Nat.mul (nat_lit 256) ec95076_11837_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_218 q p ec95076_11837_1_14 ec95076_11837_1_88 (nat_lit 256) (ec95076_11837_1_267 q p)

private theorem ec95076_11837_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11837_1_14)) (Nat.mul (nat_lit 4) ec95076_11837_1_86) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_212 q p ec95076_11837_1_14 ec95076_11837_1_86 (nat_lit 4) (ec95076_11837_1_268 q p)

private theorem ec95076_11837_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11837_1_14) ec95076_11837_1_92 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_11837_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11837_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_95 ec95076_11837_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_214 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_11837_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11837_1_14) ec95076_11837_1_95 ec95076_11837_1_92 (ec95076_11837_1_270 q p)

private theorem ec95076_11837_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_173 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_186 ec95076_11837_1_173) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_186 ec95076_11837_1_173 Bool.false Bool.false (ec95076_11837_1_265 q p)

private theorem ec95076_11837_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) ec95076_11837_1_64 ec95076_11837_1_91 → @Eq Real ec95076_11837_1_64 ec95076_11837_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_84 ec95076_11837_1_91) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_215 q p ec95076_11837_1_25 ec95076_11837_1_64 ec95076_11837_1_84 ec95076_11837_1_91 (ec95076_11837_1_272 q p)

private theorem ec95076_11837_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) ec95076_11837_1_10 ec95076_11837_1_137 → @Eq Real ec95076_11837_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11837_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_90 ec95076_11837_1_137) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_215 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11837_1_14) ec95076_11837_1_10 ec95076_11837_1_90 ec95076_11837_1_137 (ec95076_11837_1_275 q p)

private theorem ec95076_11837_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11837_1_89 ec95076_11837_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_122 ec95076_11837_1_113) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_215 q p ec95076_11837_1_12 ec95076_11837_1_89 ec95076_11837_1_122 ec95076_11837_1_113 (ec95076_11837_1_207 q p ec95076_11837_1_72 ec95076_11837_1_12 (ec95076_11837_1_198 q p) (ec95076_11837_1_231 q p)) (ec95076_11837_1_208 q p ec95076_11837_1_53 ec95076_11837_1_89 (ec95076_11837_1_188 q p) (ec95076_11837_1_234 q p))

private theorem ec95076_11837_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11837_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add (nat_lit 0) ec95076_11837_1_83) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_213 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11837_1_25 (nat_lit 0) ec95076_11837_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_11837_1_206 q p)) (ec95076_11837_1_273 q p)

private theorem ec95076_11837_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add (nat_lit 0) ec95076_11837_1_83) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_281 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec95076_11837_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_122 ec95076_11837_1_113) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_280 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_11837_1_85 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_11837_1_78)

private theorem ec95076_11837_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_11837_1_119 q p) (ec95076_11837_1_110 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_117 ec95076_11837_1_120) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_213 q p (ec95076_11837_1_119 q p) (ec95076_11837_1_110 q p) ec95076_11837_1_117 ec95076_11837_1_120 (ec95076_11837_1_207 q p ec95076_11837_1_57 (ec95076_11837_1_119 q p) (ec95076_11837_1_192 q p) (ec95076_11837_1_233 q p)) (ec95076_11837_1_208 q p ec95076_11837_1_63 (ec95076_11837_1_110 q p) (ec95076_11837_1_196 q p) (ec95076_11837_1_232 q p))

private theorem ec95076_11837_1_285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_73 q p) ec95076_11837_1_11) (Nat.add ec95076_11837_1_102 ec95076_11837_1_131) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_251 q p (ec95076_11837_1_208 q p ec95076_11837_1_76 ec95076_11837_1_11 (ec95076_11837_1_201 q p) (ec95076_11837_1_228 q p))

private theorem ec95076_11837_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 40137)) ec95076_11837_1_87) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_87 Bool.true (nat_lit 40137) (ec95076_11837_1_282 q p)

private theorem ec95076_11837_1_287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 3071)) ec95076_11837_1_168) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_168 Bool.false (nat_lit 3071) (ec95076_11837_1_283 q p)

private theorem ec95076_11837_1_288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11837_1_13 ec95076_11837_1_64 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_93 ec95076_11837_1_133) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_271 q p (ec95076_11837_1_229 q p)

private theorem ec95076_11837_1_289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_93 ec95076_11837_1_133) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_288 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_11837_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11837_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11837_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_90 ec95076_11837_1_137) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_279 q p (ec95076_11837_1_208 q p ec95076_11837_1_79 ec95076_11837_1_10 (ec95076_11837_1_204 q p) (ec95076_11837_1_209 q p))

private theorem ec95076_11837_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_90 ec95076_11837_1_137) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_290 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))

private theorem ec95076_11837_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 12031)) ec95076_11837_1_160) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_160 Bool.false (nat_lit 12031) (ec95076_11837_1_289 q p)

private theorem ec95076_11837_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 3071)) ec95076_11837_1_162) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_162 Bool.false (nat_lit 3071) (ec95076_11837_1_291 q p)

private theorem ec95076_11837_1_294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_75 q p) ec95076_11837_1_9)) (Nat.add ec95076_11837_1_98 ec95076_11837_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_264 q p (ec95076_11837_1_207 q p ec95076_11837_1_74 ec95076_11837_1_9 (ec95076_11837_1_200 q p) (ec95076_11837_1_230 q p))

private theorem ec95076_11837_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_164 ec95076_11837_1_166) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_164 ec95076_11837_1_166 Bool.false Bool.false (ec95076_11837_1_292 q p)

private theorem ec95076_11837_1_296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11837_1_206 q p) (ec95076_11837_1_119 q p) ec95076_11837_1_118 → @Eq Real (ec95076_11837_1_119 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_75 q p) ec95076_11837_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_157 ec95076_11837_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_215 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_75 q p) ec95076_11837_1_9) (ec95076_11837_1_119 q p) ec95076_11837_1_157 ec95076_11837_1_118 (ec95076_11837_1_294 q p)

private theorem ec95076_11837_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11837_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec95076_11837_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_135 ec95076_11837_1_96) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_214 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11837_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec95076_11837_1_64) ec95076_11837_1_135 ec95076_11837_1_96 (ec95076_11837_1_212 q p ec95076_11837_1_11 ec95076_11837_1_132 (nat_lit 256) (ec95076_11837_1_207 q p ec95076_11837_1_76 ec95076_11837_1_11 (ec95076_11837_1_201 q p) (ec95076_11837_1_228 q p))) (ec95076_11837_1_269 q p)

private theorem ec95076_11837_1_298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_135 ec95076_11837_1_96) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_297 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).2

private theorem ec95076_11837_1_299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_11837_1_89 (ec95076_11837_1_16 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_112 ec95076_11837_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_214 q p ec95076_11837_1_89 (ec95076_11837_1_16 q p) ec95076_11837_1_112 ec95076_11837_1_107 (ec95076_11837_1_207 q p ec95076_11837_1_53 ec95076_11837_1_89 (ec95076_11837_1_188 q p) (ec95076_11837_1_234 q p)) (ec95076_11837_1_237 q p)

private theorem ec95076_11837_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_94 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_163 ec95076_11837_1_94) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_163 ec95076_11837_1_94 Bool.false Bool.true (ec95076_11837_1_298 q p)

private theorem ec95076_11837_1_301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_112 ec95076_11837_1_107) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_299 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_11837_1_85 (ec95076_11837_1_2 q p) (ec95076_11837_1_7 q p) ec95076_11837_1_224)

private theorem ec95076_11837_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11837_1_68 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_11837_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_111 ec95076_11837_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_244 q p (ec95076_11837_1_241 q p)

private theorem ec95076_11837_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_111 ec95076_11837_1_104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_302 q p (ec95076_11837_1_50 q p).2.1

private theorem ec95076_11837_1_304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 3071)) ec95076_11837_1_158) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_158 Bool.false (nat_lit 3071) (ec95076_11837_1_301 q p)

private theorem ec95076_11837_1_305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_11837_1_156) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_156 Bool.false (nat_lit 255) (ec95076_11837_1_303 q p)

private theorem ec95076_11837_1_306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11837_1_73 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_68 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_101 ec95076_11837_1_103) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_252 q p (ec95076_11837_1_243 q p)

private theorem ec95076_11837_1_307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_101 ec95076_11837_1_103) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_306 q p (ec95076_11837_1_67 q p).1

private theorem ec95076_11837_1_308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11837_1_65 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11837_1_16 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_100 ec95076_11837_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_257 q p (ec95076_11837_1_240 q p)

private theorem ec95076_11837_1_309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_100 ec95076_11837_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_308 q p (ec95076_11837_1_49 q p).2.1

private theorem ec95076_11837_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_169 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_159 ec95076_11837_1_169) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_159 ec95076_11837_1_169 Bool.false Bool.false (ec95076_11837_1_305 q p)

private theorem ec95076_11837_1_311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_11837_1_152) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_152 Bool.false (nat_lit 255) (ec95076_11837_1_307 q p)

private theorem ec95076_11837_1_312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_11837_1_153) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_153 Bool.false (nat_lit 255) (ec95076_11837_1_309 q p)

private theorem ec95076_11837_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11837_1_110 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_73 q p) ec95076_11837_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_121 ec95076_11837_1_165) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_220 q p (ec95076_11837_1_110 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_73 q p) ec95076_11837_1_11) ec95076_11837_1_121 ec95076_11837_1_165 (ec95076_11837_1_207 q p ec95076_11837_1_63 (ec95076_11837_1_110 q p) (ec95076_11837_1_196 q p) (ec95076_11837_1_232 q p)) (ec95076_11837_1_285 q p)

private theorem ec95076_11837_1_314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_155 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_154 ec95076_11837_1_155) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_154 ec95076_11837_1_155 Bool.false Bool.false (ec95076_11837_1_311 q p)

private theorem ec95076_11837_1_315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_186 ec95076_11837_1_173) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_277 q p (ec95076_11837_1_238 q p)

private theorem ec95076_11837_1_316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_121 ec95076_11837_1_165) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_313 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_11837_1_106 q p) (ec95076_11837_1_70 q p) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec95076_11837_1_54 (ec95076_11837_1_70 q p) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3))) (@Eq.refl Bool Bool.true)).1 ((ec95076_11837_1_67 q p).2.1 ((ec95076_11837_1_50 q p).1 (ec95076_11837_1_225 q p))))

private theorem ec95076_11837_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_189 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_195 ec95076_11837_1_189) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_195 ec95076_11837_1_189 Bool.false Bool.false (ec95076_11837_1_315 q p)

private theorem ec95076_11837_1_318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11837_1_75 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11837_1_65 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_99 ec95076_11837_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_263 q p (ec95076_11837_1_256 q p)

private theorem ec95076_11837_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_99 ec95076_11837_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_318 q p (ec95076_11837_1_66 q p).1

private theorem ec95076_11837_1_320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_11837_1_179) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_179 Bool.false (nat_lit 255) (ec95076_11837_1_316 q p)

private theorem ec95076_11837_1_321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_11837_1_146) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_146 Bool.false (nat_lit 255) (ec95076_11837_1_319 q p)

private theorem ec95076_11837_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11837_1_119 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11837_1_75 q p) ec95076_11837_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_157 ec95076_11837_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_296 q p (ec95076_11837_1_208 q p ec95076_11837_1_57 (ec95076_11837_1_119 q p) (ec95076_11837_1_192 q p) (ec95076_11837_1_233 q p))

private theorem ec95076_11837_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_170 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_180 ec95076_11837_1_170) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_180 ec95076_11837_1_170 Bool.false Bool.true (ec95076_11837_1_320 q p)

private theorem ec95076_11837_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11837_1_64 ec95076_11837_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_84 ec95076_11837_1_91) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_278 q p (ec95076_11837_1_261 q p)

private theorem ec95076_11837_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_84 ec95076_11837_1_91) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_324 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_11837_1_64 ec95076_11837_1_25 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec95076_11837_1_326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_157 ec95076_11837_1_118) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_322 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_11837_1_116 q p) (ec95076_11837_1_71 q p) Bool.false (nat_lit 1) (nat_lit 2) (ec95076_11837_1_139 q p) (@Eq.refl Bool Bool.true)).1 (ec95076_11837_1_226 q p))

private theorem ec95076_11837_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_11837_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11837_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_95 ec95076_11837_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_276 q p (ec95076_11837_1_274 q p)

private theorem ec95076_11837_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 40137)) ec95076_11837_1_140) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_140 Bool.false (nat_lit 40137) (ec95076_11837_1_325 q p)

private theorem ec95076_11837_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_95 ec95076_11837_1_92) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_327 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_11837_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_11837_1_177) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_177 Bool.false (nat_lit 255) (ec95076_11837_1_326 q p)

private theorem ec95076_11837_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.mul (Nat.succ (nat_lit 47)) ec95076_11837_1_142) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_219 q p ec95076_11837_1_142 Bool.false (nat_lit 47) (ec95076_11837_1_329 q p)

private theorem ec95076_11837_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_141 ec95076_11837_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_141 ec95076_11837_1_147 Bool.false Bool.false (ec95076_11837_1_328 q p)

private theorem ec95076_11837_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_144 ec95076_11837_1_161) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_144 ec95076_11837_1_161 Bool.false Bool.false (ec95076_11837_1_331 q p)

private theorem ec95076_11837_1_334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_193 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_178 ec95076_11837_1_193) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_178 ec95076_11837_1_193 Bool.false Bool.true (ec95076_11837_1_330 q p)

private theorem ec95076_11837_1_335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_164 ec95076_11837_1_166) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_295 q p (ec95076_11837_1_293 q p)

private theorem ec95076_11837_1_336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_163 ec95076_11837_1_94) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_300 q p (ec95076_11837_1_286 q p)

private theorem ec95076_11837_1_337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_175 ec95076_11837_1_181) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_175 ec95076_11837_1_181 Bool.true Bool.false (ec95076_11837_1_336 q p)

private theorem ec95076_11837_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_159 ec95076_11837_1_169) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_310 q p (ec95076_11837_1_287 q p)

private theorem ec95076_11837_1_339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_154 ec95076_11837_1_155) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_314 q p (ec95076_11837_1_312 q p)

private theorem ec95076_11837_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_187 ec95076_11837_1_190) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_187 ec95076_11837_1_190 Bool.false Bool.false (ec95076_11837_1_339 q p)

private theorem ec95076_11837_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_144 ec95076_11837_1_161) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_333 q p (ec95076_11837_1_304 q p)

private theorem ec95076_11837_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_199 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_184 ec95076_11837_1_199) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_184 ec95076_11837_1_199 Bool.false Bool.true (ec95076_11837_1_341 q p)

private theorem ec95076_11837_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_141 ec95076_11837_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_332 q p (ec95076_11837_1_321 q p)

private theorem ec95076_11837_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_195 ec95076_11837_1_189) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_317 q p (ec95076_11837_1_335 q p)

private theorem ec95076_11837_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_221 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_203 ec95076_11837_1_221) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_203 ec95076_11837_1_221 Bool.false Bool.true (ec95076_11837_1_344 q p)

private theorem ec95076_11837_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_187 ec95076_11837_1_190) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_340 q p (ec95076_11837_1_338 q p)

private theorem ec95076_11837_1_347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_175 ec95076_11837_1_181) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_337 q p (ec95076_11837_1_343 q p)

private theorem ec95076_11837_1_348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_194 ec95076_11837_1_197) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_194 ec95076_11837_1_197 Bool.true Bool.false (ec95076_11837_1_347 q p)

private theorem ec95076_11837_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_194 ec95076_11837_1_197) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_348 q p (ec95076_11837_1_346 q p)

private theorem ec95076_11837_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) ec95076_11837_1_223 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11837_1_206 q p) (Nat.add ec95076_11837_1_222 ec95076_11837_1_223) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_216 q p ec95076_11837_1_222 ec95076_11837_1_223 Bool.true Bool.true (ec95076_11837_1_349 q p)

private theorem ec95076_11837_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) ec95076_11837_1_19 (ec95076_11837_1_145 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_150 q p

private theorem ec95076_11837_1_352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) ec95076_11837_1_1 (ec95076_11837_1_123 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_191 q p

private theorem ec95076_11837_1_354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11837_1_19 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_151 q p

private theorem ec95076_11837_1_358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11837_1_19 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11837_1_149 q p

private theorem ec95076_11837_1_360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_11837_1_106 q p) (ec95076_11837_1_114 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_11837_1_106 q p) (ec95076_11837_1_114 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 481448) ec95076_11837_1_80 (ec95076_11837_1_205 q p) (Nat.add ec95076_11837_1_222 ec95076_11837_1_223) (ec95076_11837_1_350 q p (ec95076_11837_1_345 q p (ec95076_11837_1_342 q p (ec95076_11837_1_334 q p (ec95076_11837_1_323 q p (ec95076_11837_1_219 q p ec95076_11837_1_167 Bool.true (nat_lit 255) (ec95076_11837_1_284 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_11837_1_353 q p) (ec95076_11837_1_357 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_11837_1_357 q p) (ec95076_11837_1_114 q p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_11837_1_19 (ec95076_11837_1_145 q p) (Nat.add ec95076_11837_1_44 ec95076_11837_1_58) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_11837_1_353 q p) (nat_lit 0) (ec95076_11837_1_27 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_11837_1_359 q p)) (ec95076_11837_1_354 q p (nat_lit 1) (ec95076_11837_1_353 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_11837_1_352 q p)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_11837_1_359 q p) ec95076_11837_1_44 ec95076_11837_1_58 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_11837_1_359 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_11837_1_356 q p) (nat_lit 0) ec95076_11837_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_11837_1_359 q p)) (ec95076_11837_1_358 q p ec95076_11837_1_1 (ec95076_11837_1_356 q p) (ec95076_11837_1_355 q p) (ec95076_11837_1_351 q p)) (ec95076_11837_1_226 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_11837_1_359 q p) (ec95076_11837_1_356 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_11837_1_353 q p)) ec95076_11837_1_38 ec95076_11837_1_39 (ec95076_11837_1_354 q p ec95076_11837_1_1 (ec95076_11837_1_356 q p) (ec95076_11837_1_355 q p) (ec95076_11837_1_351 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_11837_1_359 q p) (ec95076_11837_1_353 q p) ec95076_11837_1_34 (nat_lit 2) (ec95076_11837_1_358 q p (nat_lit 1) (ec95076_11837_1_353 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_11837_1_352 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec95076_11837_1_353 q p) (ec95076_11837_1_356 q p) Bool.false (nat_lit 1) (nat_lit 1) (ec95076_11837_1_139 q p))))))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem buffer_shift (hi : 1 ≤ i) (hc : P ∈ ctrlZone p)
    (h : P + Q ∈ l.buffer i) : Q ∈ l.strip i := by
  have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
  have hQ : l.dev i Q ≤ 3 * p.w0 := by
    linarith [h.1, (abs_le.mp this).1]
  exact hQ.trans (by 
                       exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_11837_1_106 q p) (ec95076_11837_1_114 q p)) (ec95076_11837_1_360 q p)))

private theorem ec95076_11931_1_6 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_11931_1_15 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_1 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_1 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_1 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_1 q p) → @LE.le Real Real.instLE (ec95076_11931_1_1 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_11931_1_1 q p)

private theorem ec95076_11931_1_47 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_1 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) ec95076_11931_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) ec95076_11931_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_11931_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_1 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_1 q p) → @LE.le Real Real.instLE (ec95076_11931_1_1 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) ec95076_11931_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_11931_1_15 q p ec95076_11931_1_21 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_11931_1_48 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_1 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) ec95076_11931_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) ec95076_11931_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_11931_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_1 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_1 q p) → @LE.le Real Real.instLE (ec95076_11931_1_1 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_11931_1_1 q p) ec95076_11931_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_11931_1_15 q p ec95076_11931_1_16 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_11931_1_64 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_11931_1_57 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_57 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_57 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11931_1_57 q p))) (And (@LT.lt Real Real.instLT (ec95076_11931_1_57 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_11931_1_57 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_57 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11931_1_57 q p))) (@LE.le Real Real.instLE (ec95076_11931_1_57 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_11931_1_57 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_11931_1_57 q p)

private theorem ec95076_11931_1_65 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec95076_11931_1_58 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_11931_1_58 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_58 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11931_1_58 q p))) (And (@LT.lt Real Real.instLT (ec95076_11931_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec95076_11931_1_58 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_11931_1_58 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11931_1_58 q p))) (@LE.le Real Real.instLE (ec95076_11931_1_58 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec95076_11931_1_58 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_11931_1_58 q p)

private theorem ec95076_11931_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_11931_1_55 ec95076_11931_1_20) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_11931_1_20) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_11931_1_20) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_11931_1_55 ec95076_11931_1_20 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_11931_1_122 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113

private theorem ec95076_11931_1_123 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113 ec95076_11931_1_19 ec95076_11931_1_113 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113

private theorem ec95076_11931_1_126 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113

private theorem ec95076_11931_1_132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_11931_1_69 q p) ec95076_11931_1_62) (ec95076_11931_1_69 q p) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec95076_11931_1_69 q p) ec95076_11931_1_62 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec95076_11931_1_52 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))

private theorem ec95076_11931_1_143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_14 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p)

private theorem ec95076_11931_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_14 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p)

private theorem ec95076_11931_1_146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) ec95076_11931_1_14 (ec95076_11931_1_139 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p)

private theorem ec95076_11931_1_173 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113 ec95076_11931_1_5 ec95076_11931_1_41 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113 ec95076_11931_1_5 ec95076_11931_1_85 ec95076_11931_1_41 ec95076_11931_1_123

private theorem ec95076_11931_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) ec95076_11931_1_2 (ec95076_11931_1_119 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) ec95076_11931_1_2 (ec95076_11931_1_69 q p) (ec95076_11931_1_119 q p) (ec95076_11931_1_146 q p)

private theorem ec95076_11931_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_76 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)

private theorem ec95076_11931_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_76 (ec95076_11931_1_195 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)

private theorem ec95076_11931_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_76 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)

private theorem ec95076_11931_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)

private theorem ec95076_11931_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_11931_1_200 q p)

private theorem ec95076_11931_1_213 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11931_1_85 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_11931_1_19 ec95076_11931_1_113 (Nat.add ec95076_11931_1_45 ec95076_11931_1_53) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11931_1_85 (nat_lit 0) (ec95076_11931_1_23 ec95076_11931_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_11931_1_125) (ec95076_11931_1_126 ec95076_11931_1_5 ec95076_11931_1_85 ec95076_11931_1_41 ec95076_11931_1_123) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_11931_1_125 ec95076_11931_1_45 ec95076_11931_1_53 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_11931_1_125 ec95076_11931_1_40 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_11931_1_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11931_1_27 (nat_lit 0) ec95076_11931_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_11931_1_125) (ec95076_11931_1_122 (nat_lit 1) ec95076_11931_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_11931_1_173) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_11931_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_11931_1_27) ec95076_11931_1_85 ec95076_11931_1_38 ec95076_11931_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_11931_1_125 ec95076_11931_1_27 ec95076_11931_1_32 (nat_lit 10000) (ec95076_11931_1_126 (nat_lit 1) ec95076_11931_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_11931_1_173)) (ec95076_11931_1_122 ec95076_11931_1_5 ec95076_11931_1_85 ec95076_11931_1_41 ec95076_11931_1_123) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_11931_1_85 ec95076_11931_1_27 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_11931_1_74)))

private theorem ec95076_11931_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_11931_1_1 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11931_1_85 (ec95076_11931_1_1 q p) ec95076_11931_1_213 (ec95076_11931_1_6 q p)

private theorem ec95076_11931_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec95076_11931_1_58 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_11931_1_65 q p).2.1 ((ec95076_11931_1_47 q p).1 (ec95076_11931_1_214 q p))

private theorem ec95076_11931_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_75 (ec95076_11931_1_194 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_75 ec95076_11931_1_13 (ec95076_11931_1_194 q p) (ec95076_11931_1_197 q p)

private theorem ec95076_11931_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) ec95076_11931_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_76 ec95076_11931_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_198 q p ec95076_11931_1_73 ec95076_11931_1_9 (ec95076_11931_1_191 q p) (ec95076_11931_1_216 q p)

private theorem ec95076_11931_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_73 (ec95076_11931_1_191 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_73 ec95076_11931_1_9 (ec95076_11931_1_191 q p) (ec95076_11931_1_216 q p)

private theorem ec95076_11931_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_72 (ec95076_11931_1_190 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_72 ec95076_11931_1_12 (ec95076_11931_1_190 q p) (ec95076_11931_1_218 q p)

private theorem ec95076_11931_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_68 (ec95076_11931_1_189 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_68 ec95076_11931_1_11 (ec95076_11931_1_189 q p) (ec95076_11931_1_219 q p)

private theorem ec95076_11931_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_60 (ec95076_11931_1_187 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_60 (ec95076_11931_1_110 q p) (ec95076_11931_1_187 q p) (ec95076_11931_1_220 q p)

private theorem ec95076_11931_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_54 (ec95076_11931_1_183 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_54 (ec95076_11931_1_116 q p) (ec95076_11931_1_183 q p) (ec95076_11931_1_221 q p)

private theorem ec95076_11931_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_51 (ec95076_11931_1_181 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_51 ec95076_11931_1_89 (ec95076_11931_1_181 q p) (ec95076_11931_1_222 q p)

private theorem ec95076_11931_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_49 (ec95076_11931_1_178 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_49 (ec95076_11931_1_18 q p) (ec95076_11931_1_178 q p) (ec95076_11931_1_223 q p)

private theorem ec95076_11931_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (ec95076_11931_1_18 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_76 ec95076_11931_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_198 q p ec95076_11931_1_49 (ec95076_11931_1_18 q p) (ec95076_11931_1_178 q p) (ec95076_11931_1_223 q p)

private theorem ec95076_11931_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_46 (ec95076_11931_1_169 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_46 (ec95076_11931_1_63 q p) (ec95076_11931_1_169 q p) (ec95076_11931_1_224 q p)

private theorem ec95076_11931_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_42 (ec95076_11931_1_162 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_42 (ec95076_11931_1_71 q p) (ec95076_11931_1_162 q p) (ec95076_11931_1_226 q p)

private theorem ec95076_11931_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_39 (ec95076_11931_1_137 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_39 (ec95076_11931_1_66 q p) (ec95076_11931_1_137 q p) (ec95076_11931_1_227 q p)

private theorem ec95076_11931_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_66 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_76 ec95076_11931_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_196 q p ec95076_11931_1_39 (ec95076_11931_1_66 q p) (ec95076_11931_1_137 q p) (ec95076_11931_1_227 q p)

private theorem ec95076_11931_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (ec95076_11931_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_76 ec95076_11931_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_198 q p ec95076_11931_1_39 (ec95076_11931_1_66 q p) (ec95076_11931_1_137 q p) (ec95076_11931_1_227 q p)

private theorem ec95076_11931_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) ec95076_11931_1_9 ec95076_11931_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_71 q p) ec95076_11931_1_9) (Nat.add ec95076_11931_1_97 ec95076_11931_1_127) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_11931_1_200 q p) (ec95076_11931_1_71 q p) ec95076_11931_1_9 ec95076_11931_1_97 ec95076_11931_1_127 (ec95076_11931_1_198 q p ec95076_11931_1_42 (ec95076_11931_1_71 q p) (ec95076_11931_1_162 q p) (ec95076_11931_1_226 q p))

private theorem ec95076_11931_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_63 q p)) ec95076_11931_1_99 → @Eq Real (ec95076_11931_1_71 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_63 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_96 ec95076_11931_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_201 q p (ec95076_11931_1_71 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_63 q p)) ec95076_11931_1_96 ec95076_11931_1_99 (ec95076_11931_1_196 q p ec95076_11931_1_42 (ec95076_11931_1_71 q p) (ec95076_11931_1_162 q p) (ec95076_11931_1_226 q p))

private theorem ec95076_11931_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_66 q p))) ec95076_11931_1_95 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_207 q p (ec95076_11931_1_66 q p) ec95076_11931_1_95 (ec95076_11931_1_230 q p)

private theorem ec95076_11931_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (ec95076_11931_1_70 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_76 ec95076_11931_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_198 q p ec95076_11931_1_29 (ec95076_11931_1_70 q p) ec95076_11931_1_102 (ec95076_11931_1_228 q p)

private theorem ec95076_11931_1_235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_29 ec95076_11931_1_102 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_29 (ec95076_11931_1_70 q p) ec95076_11931_1_102 (ec95076_11931_1_228 q p)

private theorem ec95076_11931_1_236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_70 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_76 ec95076_11931_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_196 q p ec95076_11931_1_29 (ec95076_11931_1_70 q p) ec95076_11931_1_102 (ec95076_11931_1_228 q p)

private theorem ec95076_11931_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11931_1_18 q p)) ec95076_11931_1_105 → @Eq Real (ec95076_11931_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11931_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_94 ec95076_11931_1_105) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_201 q p (ec95076_11931_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11931_1_18 q p)) ec95076_11931_1_94 ec95076_11931_1_105 (ec95076_11931_1_229 q p)

private theorem ec95076_11931_1_238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11931_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_11931_1_26 ec95076_11931_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_165 ec95076_11931_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_204 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_11931_1_26 ec95076_11931_1_13) ec95076_11931_1_11 ec95076_11931_1_165 ec95076_11931_1_117 (ec95076_11931_1_203 q p ec95076_11931_1_26 ec95076_11931_1_13 ec95076_11931_1_128 ec95076_11931_1_130 (ec95076_11931_1_208 q p ec95076_11931_1_9 ec95076_11931_1_124 (nat_lit 4) (ec95076_11931_1_196 q p ec95076_11931_1_73 ec95076_11931_1_9 (ec95076_11931_1_191 q p) (ec95076_11931_1_216 q p))) (ec95076_11931_1_196 q p ec95076_11931_1_75 ec95076_11931_1_13 (ec95076_11931_1_194 q p) (ec95076_11931_1_197 q p))) (ec95076_11931_1_198 q p ec95076_11931_1_68 ec95076_11931_1_11 (ec95076_11931_1_189 q p) (ec95076_11931_1_219 q p))

private theorem ec95076_11931_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_165 ec95076_11931_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_238 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec95076_11931_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11931_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_76 ec95076_11931_1_17) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_196 q p ec95076_11931_1_17 ec95076_11931_1_61 ec95076_11931_1_59 (ec95076_11931_1_235 q p)

private theorem ec95076_11931_1_241 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) ec95076_11931_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_76 ec95076_11931_1_17) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_198 q p ec95076_11931_1_17 ec95076_11931_1_61 ec95076_11931_1_59 (ec95076_11931_1_235 q p)

private theorem ec95076_11931_1_242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_17 ec95076_11931_1_59 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_17 ec95076_11931_1_61 ec95076_11931_1_59 (ec95076_11931_1_235 q p)

private theorem ec95076_11931_1_243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (ec95076_11931_1_70 q p) ec95076_11931_1_90 → @Eq Real (ec95076_11931_1_70 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_66 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_95 ec95076_11931_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_204 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_66 q p)) (ec95076_11931_1_70 q p) ec95076_11931_1_95 ec95076_11931_1_90 (ec95076_11931_1_233 q p)

private theorem ec95076_11931_1_244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11931_1_12) ec95076_11931_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_70 q p) ec95076_11931_1_12)) (Nat.add ec95076_11931_1_92 ec95076_11931_1_121) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_203 q p (ec95076_11931_1_70 q p) ec95076_11931_1_12 ec95076_11931_1_92 ec95076_11931_1_121 (ec95076_11931_1_236 q p)

private theorem ec95076_11931_1_245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_11931_1_174) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_174 Bool.false (nat_lit 191) (ec95076_11931_1_239 q p)

private theorem ec95076_11931_1_246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11931_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_76 ec95076_11931_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_196 q p ec95076_11931_1_4 ec95076_11931_1_27 ec95076_11931_1_35 (ec95076_11931_1_242 q p)

private theorem ec95076_11931_1_247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) ec95076_11931_1_4 ec95076_11931_1_35 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_199 q p ec95076_11931_1_4 ec95076_11931_1_27 ec95076_11931_1_35 (ec95076_11931_1_242 q p)

private theorem ec95076_11931_1_248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) ec95076_11931_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_76 ec95076_11931_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_198 q p ec95076_11931_1_4 ec95076_11931_1_27 ec95076_11931_1_35 (ec95076_11931_1_242 q p)

private theorem ec95076_11931_1_249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_11931_1_61)) (Nat.mul (nat_lit 594) ec95076_11931_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_208 q p ec95076_11931_1_61 ec95076_11931_1_88 (nat_lit 594) (ec95076_11931_1_240 q p)

private theorem ec95076_11931_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) ec95076_11931_1_9 ec95076_11931_1_127 → @Eq Real ec95076_11931_1_9 ec95076_11931_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_88 ec95076_11931_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_204 q p ec95076_11931_1_61 ec95076_11931_1_9 ec95076_11931_1_88 ec95076_11931_1_127 (ec95076_11931_1_240 q p)

private theorem ec95076_11931_1_251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11931_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_76 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_196 q p (nat_lit 1) ec95076_11931_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30000)) (ec95076_11931_1_247 q p)

private theorem ec95076_11931_1_252 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p)) ec95076_11931_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_76 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_198 q p (nat_lit 1) ec95076_11931_1_10 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30000)) (ec95076_11931_1_247 q p)

private theorem ec95076_11931_1_253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_164 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_176 ec95076_11931_1_164) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_176 ec95076_11931_1_164 Bool.false Bool.false (ec95076_11931_1_245 q p)

private theorem ec95076_11931_1_254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) ec95076_11931_1_61 ec95076_11931_1_87 → @Eq Real ec95076_11931_1_61 ec95076_11931_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_83 ec95076_11931_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_204 q p ec95076_11931_1_27 ec95076_11931_1_61 ec95076_11931_1_83 ec95076_11931_1_87 (ec95076_11931_1_246 q p)

private theorem ec95076_11931_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11931_1_10) ec95076_11931_1_84 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_11931_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11931_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_91 ec95076_11931_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_209 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_11931_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11931_1_10) ec95076_11931_1_91 ec95076_11931_1_84 (ec95076_11931_1_249 q p)

private theorem ec95076_11931_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11931_1_89 ec95076_11931_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_118 ec95076_11931_1_106) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_204 q p ec95076_11931_1_11 ec95076_11931_1_89 ec95076_11931_1_118 ec95076_11931_1_106 (ec95076_11931_1_196 q p ec95076_11931_1_68 ec95076_11931_1_11 (ec95076_11931_1_189 q p) (ec95076_11931_1_219 q p)) (ec95076_11931_1_198 q p ec95076_11931_1_51 ec95076_11931_1_89 (ec95076_11931_1_181 q p) (ec95076_11931_1_222 q p))

private theorem ec95076_11931_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_118 ec95076_11931_1_106) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_256 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_11931_1_85 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_11931_1_74)

private theorem ec95076_11931_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_71 q p) ec95076_11931_1_9) (Nat.add ec95076_11931_1_97 ec95076_11931_1_127) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_231 q p (ec95076_11931_1_217 q p)

private theorem ec95076_11931_1_259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_11931_1_116 q p) (ec95076_11931_1_110 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_111 ec95076_11931_1_115) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_210 q p (ec95076_11931_1_116 q p) (ec95076_11931_1_110 q p) ec95076_11931_1_111 ec95076_11931_1_115 (ec95076_11931_1_196 q p ec95076_11931_1_54 (ec95076_11931_1_116 q p) (ec95076_11931_1_183 q p) (ec95076_11931_1_221 q p)) (ec95076_11931_1_198 q p ec95076_11931_1_60 (ec95076_11931_1_110 q p) (ec95076_11931_1_187 q p) (ec95076_11931_1_220 q p))

private theorem ec95076_11931_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11931_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add (nat_lit 0) ec95076_11931_1_82) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_210 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_11931_1_27 (nat_lit 0) ec95076_11931_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_11931_1_200 q p)) (ec95076_11931_1_248 q p)

private theorem ec95076_11931_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11931_1_10) (Nat.mul (nat_lit 256) ec95076_11931_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_202 q p ec95076_11931_1_10 ec95076_11931_1_79 (nat_lit 256) (ec95076_11931_1_252 q p)

private theorem ec95076_11931_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add (nat_lit 0) ec95076_11931_1_82) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_260 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec95076_11931_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11931_1_10)) (Nat.mul (nat_lit 4) ec95076_11931_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_208 q p ec95076_11931_1_10 ec95076_11931_1_80 (nat_lit 4) (ec95076_11931_1_251 q p)

private theorem ec95076_11931_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_11931_1_159) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_159 Bool.false (nat_lit 191) (ec95076_11931_1_257 q p)

private theorem ec95076_11931_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 2517)) ec95076_11931_1_86) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_86 Bool.true (nat_lit 2517) (ec95076_11931_1_262 q p)

private theorem ec95076_11931_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) ec95076_11931_1_13 ec95076_11931_1_129 → @Eq Real ec95076_11931_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11931_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_81 ec95076_11931_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_204 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11931_1_10) ec95076_11931_1_13 ec95076_11931_1_81 ec95076_11931_1_129 (ec95076_11931_1_263 q p)

private theorem ec95076_11931_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11931_1_9 ec95076_11931_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_88 ec95076_11931_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_250 q p (ec95076_11931_1_217 q p)

private theorem ec95076_11931_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_88 ec95076_11931_1_127) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_267 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_11931_1_269 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_70 q p) ec95076_11931_1_12)) (Nat.add ec95076_11931_1_92 ec95076_11931_1_121) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_244 q p (ec95076_11931_1_196 q p ec95076_11931_1_72 ec95076_11931_1_12 (ec95076_11931_1_190 q p) (ec95076_11931_1_218 q p))

private theorem ec95076_11931_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 735)) ec95076_11931_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_150 Bool.false (nat_lit 735) (ec95076_11931_1_268 q p)

private theorem ec95076_11931_1_271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11931_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec95076_11931_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_81 ec95076_11931_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_266 q p (ec95076_11931_1_198 q p ec95076_11931_1_75 ec95076_11931_1_13 (ec95076_11931_1_194 q p) (ec95076_11931_1_197 q p))

private theorem ec95076_11931_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_81 ec95076_11931_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_271 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))

private theorem ec95076_11931_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_11931_1_200 q p) (ec95076_11931_1_116 q p) ec95076_11931_1_108 → @Eq Real (ec95076_11931_1_116 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_70 q p) ec95076_11931_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_151 ec95076_11931_1_108) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_204 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_70 q p) ec95076_11931_1_12) (ec95076_11931_1_116 q p) ec95076_11931_1_151 ec95076_11931_1_108 (ec95076_11931_1_269 q p)

private theorem ec95076_11931_1_274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_11931_1_149) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_149 Bool.false (nat_lit 191) (ec95076_11931_1_272 q p)

private theorem ec95076_11931_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_11931_1_89 (ec95076_11931_1_18 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_103 ec95076_11931_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_209 q p ec95076_11931_1_89 (ec95076_11931_1_18 q p) ec95076_11931_1_103 ec95076_11931_1_100 (ec95076_11931_1_196 q p ec95076_11931_1_51 ec95076_11931_1_89 (ec95076_11931_1_181 q p) (ec95076_11931_1_222 q p)) (ec95076_11931_1_225 q p)

private theorem ec95076_11931_1_276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_155 ec95076_11931_1_154) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_155 ec95076_11931_1_154 Bool.false Bool.false (ec95076_11931_1_270 q p)

private theorem ec95076_11931_1_277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_103 ec95076_11931_1_100) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_275 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_11931_1_85 (ec95076_11931_1_1 q p) (ec95076_11931_1_6 q p) ec95076_11931_1_213)

private theorem ec95076_11931_1_278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11931_1_63 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_11931_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_104 ec95076_11931_1_98) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_204 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec95076_11931_1_18 q p)) (ec95076_11931_1_63 q p) ec95076_11931_1_104 ec95076_11931_1_98 (ec95076_11931_1_208 q p (ec95076_11931_1_18 q p) ec95076_11931_1_101 (nat_lit 15) (ec95076_11931_1_196 q p ec95076_11931_1_49 (ec95076_11931_1_18 q p) (ec95076_11931_1_178 q p) (ec95076_11931_1_223 q p))) (ec95076_11931_1_198 q p ec95076_11931_1_46 (ec95076_11931_1_63 q p) (ec95076_11931_1_169 q p) (ec95076_11931_1_224 q p))

private theorem ec95076_11931_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_104 ec95076_11931_1_98) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_278 q p (ec95076_11931_1_48 q p).2.1

private theorem ec95076_11931_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 191)) ec95076_11931_1_152) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_152 Bool.false (nat_lit 191) (ec95076_11931_1_277 q p)

private theorem ec95076_11931_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_11931_1_148) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_148 Bool.false (nat_lit 15) (ec95076_11931_1_279 q p)

private theorem ec95076_11931_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11931_1_71 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_63 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_96 ec95076_11931_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_232 q p (ec95076_11931_1_196 q p ec95076_11931_1_46 (ec95076_11931_1_63 q p) (ec95076_11931_1_169 q p) (ec95076_11931_1_224 q p))

private theorem ec95076_11931_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_96 ec95076_11931_1_99) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_282 q p (ec95076_11931_1_64 q p).1

private theorem ec95076_11931_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11931_1_110 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_71 q p) ec95076_11931_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_114 ec95076_11931_1_157) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_201 q p (ec95076_11931_1_110 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_71 q p) ec95076_11931_1_9) ec95076_11931_1_114 ec95076_11931_1_157 (ec95076_11931_1_196 q p ec95076_11931_1_60 (ec95076_11931_1_110 q p) (ec95076_11931_1_187 q p) (ec95076_11931_1_220 q p)) (ec95076_11931_1_258 q p)

private theorem ec95076_11931_1_285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11931_1_66 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec95076_11931_1_18 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_94 ec95076_11931_1_105) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_237 q p (ec95076_11931_1_202 q p (ec95076_11931_1_18 q p) ec95076_11931_1_100 (nat_lit 3) (ec95076_11931_1_225 q p))

private theorem ec95076_11931_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_94 ec95076_11931_1_105) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_285 q p (ec95076_11931_1_47 q p).2.1

private theorem ec95076_11931_1_287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_153 ec95076_11931_1_161) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_153 ec95076_11931_1_161 Bool.false Bool.false (ec95076_11931_1_281 q p)

private theorem ec95076_11931_1_288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_11931_1_140) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_140 Bool.false (nat_lit 15) (ec95076_11931_1_283 q p)

private theorem ec95076_11931_1_289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_11931_1_141) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_141 Bool.false (nat_lit 15) (ec95076_11931_1_286 q p)

private theorem ec95076_11931_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_142 ec95076_11931_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_142 ec95076_11931_1_147 Bool.false Bool.false (ec95076_11931_1_288 q p)

private theorem ec95076_11931_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_176 ec95076_11931_1_164) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_253 q p (ec95076_11931_1_206 q p ec95076_11931_1_163 Bool.false (nat_lit 15) (ec95076_11931_1_204 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_11931_1_9) ec95076_11931_1_12 ec95076_11931_1_127 ec95076_11931_1_120 (ec95076_11931_1_207 q p ec95076_11931_1_9 ec95076_11931_1_127 (ec95076_11931_1_217 q p)) (ec95076_11931_1_198 q p ec95076_11931_1_72 ec95076_11931_1_12 (ec95076_11931_1_190 q p) (ec95076_11931_1_218 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2))))

private theorem ec95076_11931_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_114 ec95076_11931_1_157) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_284 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_11931_1_107 q p) (ec95076_11931_1_67 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec95076_11931_1_52 (ec95076_11931_1_67 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl Bool Bool.true)).1 ((ec95076_11931_1_64 q p).2.1 ((ec95076_11931_1_48 q p).1 (ec95076_11931_1_214 q p))))

private theorem ec95076_11931_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_11931_1_170) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_170 Bool.false (nat_lit 15) (ec95076_11931_1_292 q p)

private theorem ec95076_11931_1_294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_184 ec95076_11931_1_179) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_184 ec95076_11931_1_179 Bool.false Bool.false (ec95076_11931_1_291 q p)

private theorem ec95076_11931_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11931_1_70 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_11931_1_66 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_95 ec95076_11931_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_243 q p (ec95076_11931_1_234 q p)

private theorem ec95076_11931_1_296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_95 ec95076_11931_1_90) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_295 q p (ec95076_11931_1_65 q p).1

private theorem ec95076_11931_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_11931_1_116 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_11931_1_70 q p) ec95076_11931_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_151 ec95076_11931_1_108) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_273 q p (ec95076_11931_1_198 q p ec95076_11931_1_54 (ec95076_11931_1_116 q p) (ec95076_11931_1_183 q p) (ec95076_11931_1_221 q p))

private theorem ec95076_11931_1_298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_11931_1_136) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_136 Bool.false (nat_lit 15) (ec95076_11931_1_296 q p)

private theorem ec95076_11931_1_299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_11931_1_61 ec95076_11931_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_83 ec95076_11931_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_254 q p (ec95076_11931_1_241 q p)

private theorem ec95076_11931_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_83 ec95076_11931_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_299 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_11931_1_61 ec95076_11931_1_27 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec95076_11931_1_301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_151 ec95076_11931_1_108) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_297 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_11931_1_112 q p) (ec95076_11931_1_69 q p) Bool.false (nat_lit 1) (nat_lit 2) (ec95076_11931_1_132 q p) (@Eq.refl Bool Bool.true)).1 (ec95076_11931_1_215 q p))

private theorem ec95076_11931_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 2517)) ec95076_11931_1_131) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_131 Bool.false (nat_lit 2517) (ec95076_11931_1_300 q p)

private theorem ec95076_11931_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 15)) ec95076_11931_1_166) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_166 Bool.false (nat_lit 15) (ec95076_11931_1_301 q p)

private theorem ec95076_11931_1_304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_138 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_134 ec95076_11931_1_138) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_134 ec95076_11931_1_138 Bool.false Bool.false (ec95076_11931_1_302 q p)

private theorem ec95076_11931_1_305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_171 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_168 ec95076_11931_1_171) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_168 ec95076_11931_1_171 Bool.false Bool.false (ec95076_11931_1_303 q p)

private theorem ec95076_11931_1_306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_11931_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec95076_11931_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_91 ec95076_11931_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_255 q p (ec95076_11931_1_261 q p)

private theorem ec95076_11931_1_307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_91 ec95076_11931_1_84) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_306 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_11931_1_308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.mul (Nat.succ (nat_lit 2)) ec95076_11931_1_133) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_206 q p ec95076_11931_1_133 Bool.false (nat_lit 2) (ec95076_11931_1_307 q p)

private theorem ec95076_11931_1_309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_156 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_135 ec95076_11931_1_156) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_135 ec95076_11931_1_156 Bool.false Bool.false (ec95076_11931_1_308 q p)

private theorem ec95076_11931_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_155 ec95076_11931_1_154) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_276 q p (ec95076_11931_1_274 q p)

private theorem ec95076_11931_1_311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_153 ec95076_11931_1_161) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_287 q p (ec95076_11931_1_264 q p)

private theorem ec95076_11931_1_312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_142 ec95076_11931_1_147) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_290 q p (ec95076_11931_1_289 q p)

private theorem ec95076_11931_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_177 ec95076_11931_1_180) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_177 ec95076_11931_1_180 Bool.false Bool.false (ec95076_11931_1_312 q p)

private theorem ec95076_11931_1_314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_135 ec95076_11931_1_156) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_309 q p (ec95076_11931_1_280 q p)

private theorem ec95076_11931_1_315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_175 ec95076_11931_1_186) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_175 ec95076_11931_1_186 Bool.false Bool.false (ec95076_11931_1_314 q p)

private theorem ec95076_11931_1_316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_168 ec95076_11931_1_171) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_305 q p (ec95076_11931_1_293 q p)

private theorem ec95076_11931_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_134 ec95076_11931_1_138) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_304 q p (ec95076_11931_1_298 q p)

private theorem ec95076_11931_1_318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_184 ec95076_11931_1_179) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_294 q p (ec95076_11931_1_310 q p)

private theorem ec95076_11931_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) ec95076_11931_1_192 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_193 ec95076_11931_1_192) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p ec95076_11931_1_193 ec95076_11931_1_192 Bool.false Bool.false (ec95076_11931_1_318 q p)

private theorem ec95076_11931_1_320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_177 ec95076_11931_1_180) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_313 q p (ec95076_11931_1_311 q p)

private theorem ec95076_11931_1_321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_175 ec95076_11931_1_186) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_315 q p (ec95076_11931_1_316 q p)

private theorem ec95076_11931_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add ec95076_11931_1_193 ec95076_11931_1_192) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_319 q p (ec95076_11931_1_321 q p)

private theorem ec95076_11931_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_11931_1_200 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_205 q p

private theorem ec95076_11931_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_11931_1_14 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_144 q p

private theorem ec95076_11931_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) ec95076_11931_1_14 (ec95076_11931_1_139 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_146 q p

private theorem ec95076_11931_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) ec95076_11931_1_2 (ec95076_11931_1_119 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_182 q p

private theorem ec95076_11931_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_11931_1_14 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_11931_1_143 q p

private theorem ec95076_11931_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_11931_1_107 q p) (ec95076_11931_1_109 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_11931_1_107 q p) (ec95076_11931_1_109 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 30000) ec95076_11931_1_76 (ec95076_11931_1_195 q p) (Nat.add ec95076_11931_1_211 ec95076_11931_1_212) (ec95076_11931_1_323 q p ec95076_11931_1_211 ec95076_11931_1_212 Bool.true Bool.false (ec95076_11931_1_323 q p ec95076_11931_1_185 ec95076_11931_1_188 Bool.true Bool.false (ec95076_11931_1_323 q p ec95076_11931_1_167 ec95076_11931_1_172 Bool.true Bool.false (ec95076_11931_1_323 q p ec95076_11931_1_160 ec95076_11931_1_93 Bool.true Bool.true (ec95076_11931_1_206 q p ec95076_11931_1_158 Bool.true (nat_lit 15) (ec95076_11931_1_259 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_11931_1_328 q p) (ec95076_11931_1_325 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_11931_1_325 q p) (ec95076_11931_1_109 q p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_11931_1_14 (ec95076_11931_1_139 q p) (Nat.add ec95076_11931_1_43 ec95076_11931_1_56) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_11931_1_328 q p) (nat_lit 0) (ec95076_11931_1_24 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_11931_1_331 q p)) (ec95076_11931_1_332 q p (nat_lit 1) (ec95076_11931_1_328 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_11931_1_330 q p)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_11931_1_331 q p) ec95076_11931_1_43 ec95076_11931_1_56 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_11931_1_331 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_11931_1_326 q p) (nat_lit 0) ec95076_11931_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_11931_1_331 q p)) (ec95076_11931_1_324 q p ec95076_11931_1_2 (ec95076_11931_1_326 q p) (ec95076_11931_1_329 q p) (ec95076_11931_1_327 q p)) (ec95076_11931_1_215 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_11931_1_331 q p) (ec95076_11931_1_326 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_11931_1_328 q p)) ec95076_11931_1_34 ec95076_11931_1_33 (ec95076_11931_1_332 q p ec95076_11931_1_2 (ec95076_11931_1_326 q p) (ec95076_11931_1_329 q p) (ec95076_11931_1_327 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_11931_1_331 q p) (ec95076_11931_1_328 q p) ec95076_11931_1_30 (nat_lit 2) (ec95076_11931_1_324 q p (nat_lit 1) (ec95076_11931_1_328 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_11931_1_330 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec95076_11931_1_328 q p) (ec95076_11931_1_326 q p) Bool.false (nat_lit 1) (nat_lit 1) (ec95076_11931_1_132 q p)))))))) (ec95076_11931_1_265 q p)) (ec95076_11931_1_317 q p)) (ec95076_11931_1_320 q p)) (ec95076_11931_1_322 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem buffer_strip : l.buffer i ⊆ l.strip i :=
  fun _ h => h.1.trans (by 
                             exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_11931_1_107 q p) (ec95076_11931_1_109 q p)) (ec95076_11931_1_333 q p))))

private theorem ec95076_12065_1_24 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec95076_12065_1_31 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (@LT.lt Real Real.instLT (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec95076_12065_1_8 q p)

private theorem ec95076_12065_1_53 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec95076_12065_1_54 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec95076_12065_1_8 q p)

private theorem ec95076_12065_1_64 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec95076_12065_1_53 (nat_lit 1)

private theorem ec95076_12065_1_120 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec95076_12065_1_132 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1956) ec95076_12065_1_86 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_134 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s ec95076_12065_1_86 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_143 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_146 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_149 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec95076_12065_1_94 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_164 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_170 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec95076_12065_1_94), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 s ec95076_12065_1_94 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec95076_12065_1_94

private theorem ec95076_12065_1_173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_174 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) ec95076_12065_1_86) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1956) ec95076_12065_1_86

private theorem ec95076_12065_1_250 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_31 q p ec95076_12065_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1

private theorem ec95076_12065_1_255 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec95076_12065_1_256 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec95076_12065_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec95076_12065_1_8 q p) → @LE.le Real Real.instLE (ec95076_12065_1_8 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_54 q p ec95076_12065_1_45 (@Eq.refl Bool Bool.true)).2

private theorem ec95076_12065_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_38)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_54 q p ec95076_12065_1_38 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec95076_12065_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec95076_12065_1_8 q p) ec95076_12065_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec95076_12065_1_300 q p).2.1

private theorem ec95076_12065_1_404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec95076_12065_1_61 (ec95076_12065_1_352 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec95076_12065_1_61 (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec95076_12065_1_61 (ec95076_12065_1_352 q p)

private theorem ec95076_12065_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec95076_12065_1_350 ec95076_12065_1_45) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec95076_12065_1_45) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec95076_12065_1_45) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec95076_12065_1_350 ec95076_12065_1_45 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec95076_12065_1_447 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec95076_12065_1_358) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec95076_12065_1_61)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_12065_1_358 ec95076_12065_1_61 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec95076_12065_1_480 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_481 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_482 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_483 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_95 ec95076_12065_1_443 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443

private theorem ec95076_12065_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_485

private theorem ec95076_12065_1_488 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_485 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_485

private theorem ec95076_12065_1_490 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_485 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_485 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_485

private theorem ec95076_12065_1_494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2768900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2768900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_46 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2768900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2768900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2768900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_46 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_46 (ec95076_12065_1_464 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)

private theorem ec95076_12065_1_501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_495 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_495 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_495 q p)

private theorem ec95076_12065_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_535 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_165 ec95076_12065_1_502 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_536 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2468) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2468) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2468) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_165 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502

private theorem ec95076_12065_1_537 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_533

private theorem ec95076_12065_1_539 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_533

private theorem ec95076_12065_1_540 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_533

private theorem ec95076_12065_1_541 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_533 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_533

private theorem ec95076_12065_1_542 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_533 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_533

private theorem ec95076_12065_1_543 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_77 ec95076_12065_1_512 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_544 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_546 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_548 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)

private theorem ec95076_12065_1_549 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512

private theorem ec95076_12065_1_551 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_547

private theorem ec95076_12065_1_552 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_547

private theorem ec95076_12065_1_553 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_547 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_547 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_547

private theorem ec95076_12065_1_554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_558 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_87 (ec95076_12065_1_524 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_74 (ec95076_12065_1_523 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_560 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_74 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p)

private theorem ec95076_12065_1_563 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_564 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_98 (ec95076_12065_1_521 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_87 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_566 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_568 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_98 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p)

private theorem ec95076_12065_1_569 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_40 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_570 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73248) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73248) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73248) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p)

private theorem ec95076_12065_1_572 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_40 ec95076_12065_1_528 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528

private theorem ec95076_12065_1_573 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_575 :
    @LE.le Real Real.instLE ec95076_12065_1_61 ec95076_12065_1_358 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_447

private theorem ec95076_12065_1_577 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_556 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_571 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_579 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_556 q p)

private theorem ec95076_12065_1_581 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_582 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_571 q p)

private theorem ec95076_12065_1_583 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_561 q p)

private theorem ec95076_12065_1_584 :
    @LE.le Real Real.instLE ec95076_12065_1_358 ec95076_12065_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_447

private theorem ec95076_12065_1_596 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec95076_12065_1_465) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_12065_1_465 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_12065_1_418

private theorem ec95076_12065_1_600 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_96 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_603 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  ec95076_12065_1_143 ec95076_12065_1_588

private theorem ec95076_12065_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 d t :=
  ec95076_12065_1_174 ec95076_12065_1_588

private theorem ec95076_12065_1_605 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_96 (ec95076_12065_1_589 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_606 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  ec95076_12065_1_173 ec95076_12065_1_588

private theorem ec95076_12065_1_607 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_96 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_86 ec95076_12065_1_588 :=
  ec95076_12065_1_134 ec95076_12065_1_588

private theorem ec95076_12065_1_609 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115605568) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115605568) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115605568) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)

private theorem ec95076_12065_1_610 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_611 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_86 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_173 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_612 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_174 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1956) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1956) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1956) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_86 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_143 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_86 (ec95076_12065_1_591 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_134 (ec95076_12065_1_591 q p)

private theorem ec95076_12065_1_617 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_602

private theorem ec95076_12065_1_618 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec95076_12065_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec95076_12065_1_602

private theorem ec95076_12065_1_619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_601 q p)

private theorem ec95076_12065_1_620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_621 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_625 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_613 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_613 q p)

private theorem ec95076_12065_1_631 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_91 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_632 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_91 (ec95076_12065_1_597 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_634 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_91 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p)

private theorem ec95076_12065_1_638 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_629 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_629 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_629 q p)

private theorem ec95076_12065_1_644 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_80 (ec95076_12065_1_622 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_645 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_646 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_94 (ec95076_12065_1_623 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_170 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_146 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_648 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_164 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_649 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_136 (ec95076_12065_1_623 q p)

private theorem ec95076_12065_1_651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_653 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_80 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p)

private theorem ec95076_12065_1_655 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_650 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_650 q p)

private theorem ec95076_12065_1_656 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_650 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_650 q p)

private theorem ec95076_12065_1_658 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_88 (ec95076_12065_1_636 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_661 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_662 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)

private theorem ec95076_12065_1_664 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_665 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_667 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_660 q p)

private theorem ec95076_12065_1_668 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) ec95076_12065_1_61 ec95076_12065_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec95076_12065_1_61) (Nat.mul n ec95076_12065_1_152) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_619 q p ec95076_12065_1_61 ec95076_12065_1_152

private theorem ec95076_12065_1_672 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_139 (ec95076_12065_1_654 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_676 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9556) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9556) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9556) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)

private theorem ec95076_12065_1_677 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_678 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_679 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_680 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_681 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_673 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_673 q p)

private theorem ec95076_12065_1_689 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_57 ec95076_12065_1_355 :=
  ec95076_12065_1_481 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483

private theorem ec95076_12065_1_692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_693 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_97 (ec95076_12065_1_690 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_694 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_697 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)

private theorem ec95076_12065_1_698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_695 q p)

private theorem ec95076_12065_1_699 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_12 ec95076_12065_1_215 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)

private theorem ec95076_12065_1_700 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_695 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_695 q p)

private theorem ec95076_12065_1_705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_178 (ec95076_12065_1_701 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_706 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)

private theorem ec95076_12065_1_710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_711 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_712 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_709 q p)

private theorem ec95076_12065_1_715 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_94 (ec95076_12065_1_704 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_170 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_136 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_146 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_719 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_164 (ec95076_12065_1_704 q p)

private theorem ec95076_12065_1_721 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_73 ec95076_12065_1_438 :=
  ec95076_12065_1_532 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535

private theorem ec95076_12065_1_723 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_55 ec95076_12065_1_468 :=
  ec95076_12065_1_544 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543

private theorem ec95076_12065_1_724 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_725 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_727 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_728 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_147 (ec95076_12065_1_720 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)

private theorem ec95076_12065_1_729 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_732 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_726 q p)

private theorem ec95076_12065_1_733 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_59 (ec95076_12065_1_470 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_570 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p)

private theorem ec95076_12065_1_735 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_39 (ec95076_12065_1_471 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_567 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p)

private theorem ec95076_12065_1_736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_37 (ec95076_12065_1_474 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_562 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p)

private theorem ec95076_12065_1_737 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 ec95076_12065_1_5 ec95076_12065_1_219 :=
  ec95076_12065_1_481 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689

private theorem ec95076_12065_1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_23 ec95076_12065_1_228 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572

private theorem ec95076_12065_1_739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_46 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_498 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2768900)) (ec95076_12065_1_699 q p)

private theorem ec95076_12065_1_744 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_56 (ec95076_12065_1_472 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_609 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)

private theorem ec95076_12065_1_745 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_51 ec95076_12065_1_531 :=
  ec95076_12065_1_604 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608

private theorem ec95076_12065_1_746 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_51 ec95076_12065_1_531 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_612 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p)

private theorem ec95076_12065_1_747 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_35 (ec95076_12065_1_491 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_635 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p)

private theorem ec95076_12065_1_748 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_36 ec95076_12065_1_351 :=
  ec95076_12065_1_532 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721

private theorem ec95076_12065_1_750 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_52 (ec95076_12065_1_516 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_651 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p)

private theorem ec95076_12065_1_751 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p)) (ec95076_12065_1_352 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_647 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p)

private theorem ec95076_12065_1_752 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_58 (ec95076_12065_1_518 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_649 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p)

private theorem ec95076_12065_1_753 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 ec95076_12065_1_1 ec95076_12065_1_226 :=
  ec95076_12065_1_544 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723

private theorem ec95076_12065_1_755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_43 (ec95076_12065_1_514 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_658 q p ec95076_12065_1_43 (ec95076_12065_1_365 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p)

private theorem ec95076_12065_1_757 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) ec95076_12065_1_21 ec95076_12065_1_243 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_562 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p)

private theorem ec95076_12065_1_758 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) ec95076_12065_1_2 ec95076_12065_1_189 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_570 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p)

private theorem ec95076_12065_1_759 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) ec95076_12065_1_28 ec95076_12065_1_242 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_567 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p)

private theorem ec95076_12065_1_760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_84 (ec95076_12065_1_538 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)

private theorem ec95076_12065_1_762 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 ec95076_12065_1_17 ec95076_12065_1_223 :=
  ec95076_12065_1_532 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748

private theorem ec95076_12065_1_765 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) ec95076_12065_1_11 ec95076_12065_1_234 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_609 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p)

private theorem ec95076_12065_1_766 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 ec95076_12065_1_588 ec95076_12065_1_3 ec95076_12065_1_230 :=
  ec95076_12065_1_604 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745

private theorem ec95076_12065_1_767 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1956) ec95076_12065_1_86 (ec95076_12065_1_591 q p) ec95076_12065_1_3 ec95076_12065_1_230 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_612 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p)

private theorem ec95076_12065_1_768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) ec95076_12065_1_4 (ec95076_12065_1_433 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_635 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p)

private theorem ec95076_12065_1_770 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_50 (ec95076_12065_1_640 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_692 q p ec95076_12065_1_50 (ec95076_12065_1_362 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p)

private theorem ec95076_12065_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_12065_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_165 (nat_lit 1)) :=
  ec95076_12065_1_536 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec95076_12065_1_762

private theorem ec95076_12065_1_774 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_623 q p) ec95076_12065_1_13 ec95076_12065_1_213 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_649 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)

private theorem ec95076_12065_1_775 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) ec95076_12065_1_20 ec95076_12065_1_229 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_651 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)

private theorem ec95076_12065_1_776 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_16 ec95076_12065_1_206 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_658 q p ec95076_12065_1_16 (ec95076_12065_1_453 q p) ec95076_12065_1_206 (ec95076_12065_1_755 q p)

private theorem ec95076_12065_1_777 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_79 ec95076_12065_1_530 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_79 (ec95076_12065_1_590 q p) ec95076_12065_1_530 (ec95076_12065_1_705 q p)

private theorem ec95076_12065_1_779 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_96 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_600 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115605568)) (ec95076_12065_1_765 q p)

private theorem ec95076_12065_1_780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_58 (ec95076_12065_1_687 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_716 q p ec95076_12065_1_58 (ec95076_12065_1_365 q p) (ec95076_12065_1_687 q p) (ec95076_12065_1_715 q p)

private theorem ec95076_12065_1_781 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_390 (ec95076_12065_1_778 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_782 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_783 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_390 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)

private theorem ec95076_12065_1_786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_788 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_789 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_790 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_791 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_792 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_793 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_784 q p)

private theorem ec95076_12065_1_794 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_41 (ec95076_12065_1_489 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)

private theorem ec95076_12065_1_796 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_83 (ec95076_12065_1_696 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_83 (ec95076_12065_1_365 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p)

private theorem ec95076_12065_1_797 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_661 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12259964326927113589125711584710181102159796136776302592)) (ec95076_12065_1_776 q p)

private theorem ec95076_12065_1_798 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_7 ec95076_12065_1_197 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_692 q p ec95076_12065_1_7 (ec95076_12065_1_590 q p) ec95076_12065_1_197 (ec95076_12065_1_770 q p)

private theorem ec95076_12065_1_799 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) ec95076_12065_1_27 (ec95076_12065_1_425 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_676 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p)

private theorem ec95076_12065_1_800 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_139 ec95076_12065_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_675 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p)

private theorem ec95076_12065_1_801 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_47 ec95076_12065_1_375 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_777 q p)

private theorem ec95076_12065_1_802 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_718 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p)

private theorem ec95076_12065_1_803 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_13 (ec95076_12065_1_594 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_716 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p)

private theorem ec95076_12065_1_805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_18 ec95076_12065_1_199 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_707 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_801 q p)

private theorem ec95076_12065_1_806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_42 (ec95076_12065_1_630 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_42 (ec95076_12065_1_453 q p) (ec95076_12065_1_630 q p) (ec95076_12065_1_796 q p)

private theorem ec95076_12065_1_807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_706 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460)) (ec95076_12065_1_805 q p)

private theorem ec95076_12065_1_808 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_15 ec95076_12065_1_205 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_725 q p ec95076_12065_1_15 (ec95076_12065_1_585 q p) ec95076_12065_1_205 (ec95076_12065_1_806 q p)

private theorem ec95076_12065_1_809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_724 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664613997892458157812832414654791680)) (ec95076_12065_1_808 q p)

private theorem ec95076_12065_1_810 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_372 (ec95076_12065_1_772 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p)

private theorem ec95076_12065_1_811 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec95076_12065_1_40 ec95076_12065_1_528 (Nat.add ec95076_12065_1_252 ec95076_12065_1_343) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 (nat_lit 0) (ec95076_12065_1_60 ec95076_12065_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec95076_12065_1_555) (ec95076_12065_1_569 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_555 ec95076_12065_1_252 ec95076_12065_1_343 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_555 ec95076_12065_1_156 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec95076_12065_1_555 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec95076_12065_1_555) (ec95076_12065_1_563 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_12065_1_738) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_555 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec95076_12065_1_61) ec95076_12065_1_465 ec95076_12065_1_138 ec95076_12065_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec95076_12065_1_555 ec95076_12065_1_61 ec95076_12065_1_81 (nat_lit 10000) (ec95076_12065_1_569 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec95076_12065_1_738)) (ec95076_12065_1_563 ec95076_12065_1_23 ec95076_12065_1_465 ec95076_12065_1_228 ec95076_12065_1_572) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec95076_12065_1_465 ec95076_12065_1_61 Bool.false (nat_lit 10000) (nat_lit 0) ec95076_12065_1_418)))

private theorem ec95076_12065_1_812 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec95076_12065_1_465) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_8 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_12065_1_465 (ec95076_12065_1_8 q p) (ec95076_12065_1_24 q p) ec95076_12065_1_811

private theorem ec95076_12065_1_813 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_357 (ec95076_12065_1_769 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p)

private theorem ec95076_12065_1_814 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_344 (ec95076_12065_1_764 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p)

private theorem ec95076_12065_1_815 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (ec95076_12065_1_44 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 ec95076_12065_1_344) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_785 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p)

private theorem ec95076_12065_1_816 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_331 (ec95076_12065_1_761 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p)

private theorem ec95076_12065_1_817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_325 (ec95076_12065_1_756 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)

private theorem ec95076_12065_1_818 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_295 (ec95076_12065_1_749 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p)

private theorem ec95076_12065_1_819 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_208 (ec95076_12065_1_741 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)

private theorem ec95076_12065_1_820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_135 (ec95076_12065_1_691 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p)

private theorem ec95076_12065_1_821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_75 (ec95076_12065_1_592 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p)

private theorem ec95076_12065_1_822 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_49 ec95076_12065_1_466 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)

private theorem ec95076_12065_1_823 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) ec95076_12065_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_390 ec95076_12065_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_785 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) ec95076_12065_1_0 ec95076_12065_1_195 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_782 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_12065_1_358) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_390 ec95076_12065_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_783 q p ec95076_12065_1_0 ec95076_12065_1_358 ec95076_12065_1_195 (ec95076_12065_1_822 q p)

private theorem ec95076_12065_1_826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec95076_12065_1_358) (Nat.mul (nat_lit 1) ec95076_12065_1_420) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_786 q p ec95076_12065_1_358 ec95076_12065_1_420 (nat_lit 1) (ec95076_12065_1_823 q p)

private theorem ec95076_12065_1_827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_576 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_448 ec95076_12065_1_576) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_448 ec95076_12065_1_576 Bool.true Bool.false (ec95076_12065_1_791 q p ec95076_12065_1_421 Bool.true (nat_lit 785) (ec95076_12065_1_793 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_784 q p)) (ec95076_12065_1_785 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10384)) (ec95076_12065_1_824 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec95076_12065_1_828 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_475 (ec95076_12065_1_44 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_452 ec95076_12065_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p ec95076_12065_1_475 (ec95076_12065_1_44 q p) ec95076_12065_1_452 ec95076_12065_1_505 (ec95076_12065_1_783 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p)) (ec95076_12065_1_815 q p)

private theorem ec95076_12065_1_829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_12065_1_602 (Nat.add ec95076_12065_1_402 ec95076_12065_1_417) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_602 ec95076_12065_1_402 ec95076_12065_1_417 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_602 ec95076_12065_1_126 ec95076_12065_1_62 ec95076_12065_1_200 ec95076_12065_1_308 (ec95076_12065_1_617 ec95076_12065_1_61 ec95076_12065_1_163 (nat_lit 425) (ec95076_12065_1_606 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_12065_1_766)) (ec95076_12065_1_618 ec95076_12065_1_33 ec95076_12065_1_291 (nat_lit 32) (ec95076_12065_1_603 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec95076_12065_1_165 ec95076_12065_1_502 (Nat.add ec95076_12065_1_428 ec95076_12065_1_657) ec95076_12065_1_126 ec95076_12065_1_62 (Nat.mul (nat_lit 425) ec95076_12065_1_240) (Nat.mul (nat_lit 32) ec95076_12065_1_292) (ec95076_12065_1_541 ec95076_12065_1_61 ec95076_12065_1_240 (nat_lit 425) (ec95076_12065_1_534 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec95076_12065_1_762)) (ec95076_12065_1_537 ec95076_12065_1_33 ec95076_12065_1_292 (nat_lit 32) (ec95076_12065_1_536 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_542 ec95076_12065_1_428 ec95076_12065_1_657 Bool.false Bool.false (ec95076_12065_1_540 ec95076_12065_1_408 Bool.false (nat_lit 127) (ec95076_12065_1_539 ec95076_12065_1_61 ec95076_12065_1_32 ec95076_12065_1_212 ec95076_12065_1_306 ec95076_12065_1_773 (ec95076_12065_1_534 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_32 ec95076_12065_1_575 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_32 ec95076_12065_1_358 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec95076_12065_1_542 ec95076_12065_1_449 ec95076_12065_1_529 Bool.false Bool.false (ec95076_12065_1_539 ec95076_12065_1_110 ec95076_12065_1_70 ec95076_12065_1_294 ec95076_12065_1_346 (ec95076_12065_1_537 ec95076_12065_1_61 ec95076_12065_1_212 (nat_lit 297) ec95076_12065_1_773) (ec95076_12065_1_541 ec95076_12065_1_30 ec95076_12065_1_337 (nat_lit 32) (ec95076_12065_1_534 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec95076_12065_1_95 ec95076_12065_1_443 (Nat.add ec95076_12065_1_430 ec95076_12065_1_427) ec95076_12065_1_110 ec95076_12065_1_70 (Nat.mul (nat_lit 297) ec95076_12065_1_151) (Nat.mul (nat_lit 32) ec95076_12065_1_202) (ec95076_12065_1_488 ec95076_12065_1_61 ec95076_12065_1_151 (nat_lit 297) (ec95076_12065_1_480 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_12065_1_737)) (ec95076_12065_1_486 ec95076_12065_1_30 ec95076_12065_1_202 (nat_lit 32) (ec95076_12065_1_482 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_485 ec95076_12065_1_430 ec95076_12065_1_427 Bool.false Bool.false (ec95076_12065_1_490 ec95076_12065_1_406 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_12065_1_485 ec95076_12065_1_110 ec95076_12065_1_65 ec95076_12065_1_245 ec95076_12065_1_314 (ec95076_12065_1_486 ec95076_12065_1_61 ec95076_12065_1_142 (nat_lit 297) (ec95076_12065_1_482 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_12065_1_737)) (ec95076_12065_1_488 ec95076_12065_1_34 ec95076_12065_1_275 (nat_lit 128) (ec95076_12065_1_480 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec95076_12065_1_77 ec95076_12065_1_512 (Nat.add ec95076_12065_1_376 ec95076_12065_1_424) ec95076_12065_1_110 ec95076_12065_1_65 (Nat.mul (nat_lit 297) ec95076_12065_1_166) (Nat.mul (nat_lit 128) ec95076_12065_1_285) (ec95076_12065_1_551 ec95076_12065_1_61 ec95076_12065_1_166 (nat_lit 297) (ec95076_12065_1_549 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_12065_1_753)) (ec95076_12065_1_552 ec95076_12065_1_34 ec95076_12065_1_285 (nat_lit 128) (ec95076_12065_1_546 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_12065_1_547 ec95076_12065_1_376 ec95076_12065_1_424 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_547 ec95076_12065_1_359 Bool.false (nat_lit 593) (ec95076_12065_1_553 ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_169 ec95076_12065_1_193 (ec95076_12065_1_546 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_12065_1_753) (ec95076_12065_1_549 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723) ec95076_12065_1_575)) (ec95076_12065_1_553 ec95076_12065_1_367 ec95076_12065_1_71 ec95076_12065_1_296 ec95076_12065_1_323 (ec95076_12065_1_552 ec95076_12065_1_358 ec95076_12065_1_246 (nat_lit 594) (ec95076_12065_1_546 ec95076_12065_1_1 ec95076_12065_1_358 ec95076_12065_1_226 ec95076_12065_1_723)) (ec95076_12065_1_551 ec95076_12065_1_34 ec95076_12065_1_268 (nat_lit 256) (ec95076_12065_1_549 ec95076_12065_1_55 ec95076_12065_1_34 ec95076_12065_1_468 ec95076_12065_1_543)) ec95076_12065_1_256))))) (ec95076_12065_1_490 ec95076_12065_1_409 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_485 ec95076_12065_1_66 ec95076_12065_1_30 ec95076_12065_1_326 ec95076_12065_1_237 (ec95076_12065_1_486 ec95076_12065_1_34 ec95076_12065_1_259 (nat_lit 4) (ec95076_12065_1_482 ec95076_12065_1_57 ec95076_12065_1_34 ec95076_12065_1_355 ec95076_12065_1_483)) (ec95076_12065_1_480 ec95076_12065_1_5 ec95076_12065_1_30 ec95076_12065_1_219 ec95076_12065_1_689) ec95076_12065_1_120))))) (ec95076_12065_1_540 ec95076_12065_1_517 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_533 ec95076_12065_1_239 ec95076_12065_1_33 ec95076_12065_1_463 ec95076_12065_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec95076_12065_1_533 ec95076_12065_1_63 ec95076_12065_1_30 ec95076_12065_1_334 ec95076_12065_1_340 (ec95076_12065_1_537 ec95076_12065_1_32 ec95076_12065_1_322 (nat_lit 4) (ec95076_12065_1_536 ec95076_12065_1_36 ec95076_12065_1_32 ec95076_12065_1_351 ec95076_12065_1_721)) (ec95076_12065_1_536 ec95076_12065_1_73 ec95076_12065_1_30 ec95076_12065_1_438 ec95076_12065_1_535)) (ec95076_12065_1_534 ec95076_12065_1_17 ec95076_12065_1_33 ec95076_12065_1_223 ec95076_12065_1_748) ec95076_12065_1_255)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_12065_1_602 ec95076_12065_1_388 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_12065_1_602 ec95076_12065_1_33 ec95076_12065_1_475 ec95076_12065_1_280 ec95076_12065_1_233 (ec95076_12065_1_606 ec95076_12065_1_51 ec95076_12065_1_33 ec95076_12065_1_531 ec95076_12065_1_608) (ec95076_12065_1_603 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745) ec95076_12065_1_596))

private theorem ec95076_12065_1_830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_367 ec95076_12065_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_442 ec95076_12065_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p ec95076_12065_1_367 ec95076_12065_1_71 ec95076_12065_1_442 ec95076_12065_1_525 (ec95076_12065_1_792 q p ec95076_12065_1_358 ec95076_12065_1_422 (nat_lit 594) (ec95076_12065_1_825 q p)) (ec95076_12065_1_786 q p ec95076_12065_1_34 ec95076_12065_1_515 (nat_lit 256) (ec95076_12065_1_785 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p)))

private theorem ec95076_12065_1_831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_442 ec95076_12065_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_830 q p ec95076_12065_1_256

private theorem ec95076_12065_1_832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_643 ec95076_12065_1_642) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_643 ec95076_12065_1_642 Bool.false Bool.false (ec95076_12065_1_831 q p)

private theorem ec95076_12065_1_833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec95076_12065_1_361 q p) (ec95076_12065_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_444 ec95076_12065_1_510) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_784 q p) (ec95076_12065_1_361 q p) (ec95076_12065_1_72 q p) ec95076_12065_1_444 ec95076_12065_1_510 (ec95076_12065_1_783 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)) (ec95076_12065_1_786 q p (ec95076_12065_1_44 q p) ec95076_12065_1_505 (nat_lit 2) (ec95076_12065_1_815 q p))

private theorem ec95076_12065_1_834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_362 q p) (ec95076_12065_1_590 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_492 ec95076_12065_1_458) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_793 q p (ec95076_12065_1_362 q p) (ec95076_12065_1_590 q p) ec95076_12065_1_492 ec95076_12065_1_458 (ec95076_12065_1_783 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)) (ec95076_12065_1_785 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p))

private theorem ec95076_12065_1_835 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_444 ec95076_12065_1_510) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_833 q p (ec95076_12065_1_302 q p)

private theorem ec95076_12065_1_836 :
    @LE.le Real Real.instLE ec95076_12065_1_126 ec95076_12065_1_484 :=
  ec95076_12065_1_132 ec95076_12065_1_588 (Nat.add ec95076_12065_1_402 ec95076_12065_1_417) ec95076_12065_1_126 ec95076_12065_1_484 ec95076_12065_1_203 (Nat.mul (nat_lit 32) ec95076_12065_1_196) (ec95076_12065_1_618 ec95076_12065_1_61 ec95076_12065_1_171 (nat_lit 425) (ec95076_12065_1_603 (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_12065_1_766)) (ec95076_12065_1_617 ec95076_12065_1_475 ec95076_12065_1_196 (nat_lit 32) (ec95076_12065_1_606 ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 ec95076_12065_1_745)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec95076_12065_1_829

private theorem ec95076_12065_1_837 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec95076_12065_1_628) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_628 Bool.false (nat_lit 31) (ec95076_12065_1_835 q p)

private theorem ec95076_12065_1_838 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_452 ec95076_12065_1_505) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_828 q p (ec95076_12065_1_812 q p)

private theorem ec95076_12065_1_839 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_32 ec95076_12065_1_358 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_422 ec95076_12065_1_497) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_358 ec95076_12065_1_32 ec95076_12065_1_422 ec95076_12065_1_497 (ec95076_12065_1_825 q p) (ec95076_12065_1_785 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p))

private theorem ec95076_12065_1_840 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_422 ec95076_12065_1_497) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_839 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec95076_12065_1_841 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_33 ec95076_12065_1_239 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_671 ec95076_12065_1_478) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_239 ec95076_12065_1_33 ec95076_12065_1_671 ec95076_12065_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_12065_1_784 q p) ec95076_12065_1_63 ec95076_12065_1_30 ec95076_12065_1_504 ec95076_12065_1_508 (ec95076_12065_1_792 q p ec95076_12065_1_32 ec95076_12065_1_499 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_331 ec95076_12065_1_32 (ec95076_12065_1_761 q p) (ec95076_12065_1_814 q p))) (ec95076_12065_1_783 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p))

private theorem ec95076_12065_1_842 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_671 ec95076_12065_1_478) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_841 q p ec95076_12065_1_255

private theorem ec95076_12065_1_843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_641 ec95076_12065_1_626) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_641 ec95076_12065_1_626 Bool.false Bool.false (ec95076_12065_1_837 q p)

private theorem ec95076_12065_1_844 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_633) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_633 Bool.false (nat_lit 63) (ec95076_12065_1_838 q p)

private theorem ec95076_12065_1_845 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_475 ec95076_12065_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_477 ec95076_12065_1_450) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_33 ec95076_12065_1_475 ec95076_12065_1_477 ec95076_12065_1_450 (ec95076_12065_1_783 q p ec95076_12065_1_295 ec95076_12065_1_33 (ec95076_12065_1_749 q p) (ec95076_12065_1_817 q p)) (ec95076_12065_1_785 q p ec95076_12065_1_75 ec95076_12065_1_475 (ec95076_12065_1_592 q p) (ec95076_12065_1_820 q p))

private theorem ec95076_12065_1_846 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 255)) ec95076_12065_1_599) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_599 Bool.false (nat_lit 255) (ec95076_12065_1_840 q p)

private theorem ec95076_12065_1_847 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_477 ec95076_12065_1_450) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_845 q p ec95076_12065_1_596

private theorem ec95076_12065_1_848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_200 ec95076_12065_1_260) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_620 q p ec95076_12065_1_126 ec95076_12065_1_484 ec95076_12065_1_200 ec95076_12065_1_260 (ec95076_12065_1_621 q p ec95076_12065_1_61 ec95076_12065_1_163 (nat_lit 425) (ec95076_12065_1_611 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_12065_1_767 q p))) (ec95076_12065_1_625 q p ec95076_12065_1_475 ec95076_12065_1_233 (nat_lit 32) (ec95076_12065_1_615 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p))) ec95076_12065_1_836

private theorem ec95076_12065_1_849 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_702) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_702 Bool.false (nat_lit 63) (ec95076_12065_1_842 q p)

private theorem ec95076_12065_1_850 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) ec95076_12065_1_416 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_613 q p) ec95076_12065_1_381 ec95076_12065_1_416 Bool.false Bool.false (ec95076_12065_1_848 q p)

private theorem ec95076_12065_1_851 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_12065_1_598) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_598 Bool.false (nat_lit 63) (ec95076_12065_1_847 q p)

private theorem ec95076_12065_1_852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_684 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_624 ec95076_12065_1_684) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_624 ec95076_12065_1_684 Bool.false Bool.false (ec95076_12065_1_846 q p)

private theorem ec95076_12065_1_853 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_703 ec95076_12065_1_740) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_703 ec95076_12065_1_740 Bool.false Bool.false (ec95076_12065_1_849 q p)

private theorem ec95076_12065_1_854 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) (Nat.add ec95076_12065_1_469 ec95076_12065_1_441) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_790 q p (ec95076_12065_1_462 q p) ec95076_12065_1_363 ec95076_12065_1_469 ec95076_12065_1_441 (ec95076_12065_1_785 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)) (ec95076_12065_1_826 q p)

private theorem ec95076_12065_1_855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_613 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_850 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_613 q p) ec95076_12065_1_389 Bool.false (nat_lit 31) (ec95076_12065_1_620 q p ec95076_12065_1_475 (ec95076_12065_1_44 q p) ec95076_12065_1_196 ec95076_12065_1_291 (ec95076_12065_1_611 q p ec95076_12065_1_3 ec95076_12065_1_475 ec95076_12065_1_230 (ec95076_12065_1_746 q p)) (ec95076_12065_1_615 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p)) (ec95076_12065_1_812 q p)))

private theorem ec95076_12065_1_856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_784 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) (Nat.add ec95076_12065_1_439 ec95076_12065_1_441) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_790 q p (ec95076_12065_1_361 q p) ec95076_12065_1_363 ec95076_12065_1_439 ec95076_12065_1_441 (ec95076_12065_1_785 q p ec95076_12065_1_49 (ec95076_12065_1_361 q p) ec95076_12065_1_466 (ec95076_12065_1_821 q p)) (ec95076_12065_1_826 q p)

private theorem ec95076_12065_1_857 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_82 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_132 (ec95076_12065_1_591 q p) (Nat.add ec95076_12065_1_381 ec95076_12065_1_416) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_203 (Nat.mul (nat_lit 32) ec95076_12065_1_280) (ec95076_12065_1_625 q p ec95076_12065_1_61 ec95076_12065_1_171 (nat_lit 425) (ec95076_12065_1_615 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_12065_1_767 q p))) (ec95076_12065_1_621 q p (ec95076_12065_1_44 q p) ec95076_12065_1_280 (nat_lit 32) (ec95076_12065_1_611 q p ec95076_12065_1_51 (ec95076_12065_1_44 q p) ec95076_12065_1_531 (ec95076_12065_1_616 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_855 q p)

private theorem ec95076_12065_1_858 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec95076_12065_1_358 ec95076_12065_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_410 ec95076_12065_1_420) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_789 q p ec95076_12065_1_61 ec95076_12065_1_358 ec95076_12065_1_410 ec95076_12065_1_420 (ec95076_12065_1_783 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10384)) (ec95076_12065_1_824 q p)) (ec95076_12065_1_823 q p)

private theorem ec95076_12065_1_859 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_410 ec95076_12065_1_420) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_858 q p ec95076_12065_1_447

private theorem ec95076_12065_1_860 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 785)) ec95076_12065_1_550) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_550 Bool.false (nat_lit 785) (ec95076_12065_1_859 q p)

private theorem ec95076_12065_1_861 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_217 ec95076_12065_1_328) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_561 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_217 ec95076_12065_1_328 (ec95076_12065_1_583 q p ec95076_12065_1_61 ec95076_12065_1_145 (nat_lit 425) (ec95076_12065_1_565 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_12065_1_758 q p))) (ec95076_12065_1_581 q p (ec95076_12065_1_44 q p) ec95076_12065_1_299 (nat_lit 32) (ec95076_12065_1_554 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_862 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_218 ec95076_12065_1_305) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_556 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_218 ec95076_12065_1_305 (ec95076_12065_1_574 q p ec95076_12065_1_61 ec95076_12065_1_154 (nat_lit 425) (ec95076_12065_1_568 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec95076_12065_1_759 q p))) (ec95076_12065_1_577 q p (ec95076_12065_1_44 q p) ec95076_12065_1_263 (nat_lit 32) (ec95076_12065_1_566 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_863 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_241 ec95076_12065_1_324) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_571 q p) ec95076_12065_1_126 (ec95076_12065_1_82 q p) ec95076_12065_1_241 ec95076_12065_1_324 (ec95076_12065_1_573 q p ec95076_12065_1_61 ec95076_12065_1_140 (nat_lit 425) (ec95076_12065_1_557 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec95076_12065_1_757 q p))) (ec95076_12065_1_578 q p (ec95076_12065_1_44 q p) ec95076_12065_1_282 (nat_lit 32) (ec95076_12065_1_560 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p))) (ec95076_12065_1_857 q p)

private theorem ec95076_12065_1_864 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.mul (Nat.succ (nat_lit 1)) ec95076_12065_1_405) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_580 q p ec95076_12065_1_405 Bool.false (nat_lit 1) (ec95076_12065_1_862 q p)

private theorem ec95076_12065_1_865 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.mul (Nat.succ (nat_lit 3)) ec95076_12065_1_401) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_582 q p ec95076_12065_1_401 Bool.false (nat_lit 3) (ec95076_12065_1_863 q p)

private theorem ec95076_12065_1_866 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.mul (Nat.succ (nat_lit 39)) ec95076_12065_1_411) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_579 q p ec95076_12065_1_411 Bool.false (nat_lit 39) (ec95076_12065_1_861 q p)

private theorem ec95076_12065_1_867 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) ec95076_12065_1_437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_561 q p) ec95076_12065_1_429 ec95076_12065_1_437 Bool.false Bool.false (ec95076_12065_1_866 q p)

private theorem ec95076_12065_1_868 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) ec95076_12065_1_431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_571 q p) ec95076_12065_1_432 ec95076_12065_1_431 Bool.false Bool.false (ec95076_12065_1_865 q p)

private theorem ec95076_12065_1_869 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) ec95076_12065_1_435 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_556 q p) ec95076_12065_1_434 ec95076_12065_1_435 Bool.false Bool.false (ec95076_12065_1_864 q p)

private theorem ec95076_12065_1_870 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_624 ec95076_12065_1_684) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_852 q p (ec95076_12065_1_791 q p ec95076_12065_1_682 Bool.false (nat_lit 63) (ec95076_12065_1_789 q p ec95076_12065_1_66 ec95076_12065_1_30 ec95076_12065_1_526 ec95076_12065_1_506 (ec95076_12065_1_792 q p ec95076_12065_1_34 ec95076_12065_1_513 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_372 ec95076_12065_1_34 (ec95076_12065_1_772 q p) (ec95076_12065_1_781 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_357 ec95076_12065_1_30 (ec95076_12065_1_769 q p) (ec95076_12065_1_810 q p)) ec95076_12065_1_120))

private theorem ec95076_12065_1_871 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_571 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_868 q p (ec95076_12065_1_582 q p ec95076_12065_1_395 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_571 q p) (ec95076_12065_1_89 q p) (ec95076_12065_1_362 q p) ec95076_12065_1_304 ec95076_12065_1_216 (ec95076_12065_1_573 q p (ec95076_12065_1_44 q p) ec95076_12065_1_257 (nat_lit 4) (ec95076_12065_1_557 q p ec95076_12065_1_37 (ec95076_12065_1_44 q p) (ec95076_12065_1_474 q p) (ec95076_12065_1_559 q p))) (ec95076_12065_1_560 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p)) (ec95076_12065_1_303 q p)))

private theorem ec95076_12065_1_872 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_561 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_867 q p (ec95076_12065_1_579 q p ec95076_12065_1_396 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec95076_12065_1_44 q p)) (ec95076_12065_1_360 q p) ec95076_12065_1_318 ec95076_12065_1_210 (ec95076_12065_1_583 q p (ec95076_12065_1_44 q p) ec95076_12065_1_266 (nat_lit 40) (ec95076_12065_1_565 q p ec95076_12065_1_59 (ec95076_12065_1_44 q p) (ec95076_12065_1_470 q p) (ec95076_12065_1_558 q p))) (ec95076_12065_1_554 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p)) (ec95076_12065_1_54 q p ec95076_12065_1_48 (@Eq.refl Bool Bool.true)).2.2.1))

private theorem ec95076_12065_1_873 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_556 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_869 q p (ec95076_12065_1_580 q p ec95076_12065_1_400 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_556 q p) (ec95076_12065_1_72 q p) (ec95076_12065_1_361 q p) ec95076_12065_1_309 ec95076_12065_1_201 (ec95076_12065_1_574 q p (ec95076_12065_1_44 q p) ec95076_12065_1_289 (nat_lit 2) (ec95076_12065_1_568 q p ec95076_12065_1_39 (ec95076_12065_1_44 q p) (ec95076_12065_1_471 q p) (ec95076_12065_1_564 q p))) (ec95076_12065_1_566 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p)) (ec95076_12065_1_302 q p)))

private theorem ec95076_12065_1_874 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_102 (ec95076_12065_1_374 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73248) ec95076_12065_1_87 (ec95076_12065_1_524 q p) (Nat.add ec95076_12065_1_429 ec95076_12065_1_437) ec95076_12065_1_102 (ec95076_12065_1_374 q p) (Nat.mul (nat_lit 2125) ec95076_12065_1_168) (Nat.mul (nat_lit 4) ec95076_12065_1_191) (ec95076_12065_1_581 q p ec95076_12065_1_61 ec95076_12065_1_168 (nat_lit 2125) (ec95076_12065_1_554 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_12065_1_758 q p))) (ec95076_12065_1_583 q p (ec95076_12065_1_360 q p) ec95076_12065_1_191 (nat_lit 4) (ec95076_12065_1_565 q p ec95076_12065_1_2 (ec95076_12065_1_360 q p) ec95076_12065_1_189 (ec95076_12065_1_733 q p))) (nat_lit 7) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_872 q p)

private theorem ec95076_12065_1_875 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_373 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7440) ec95076_12065_1_74 (ec95076_12065_1_523 q p) (Nat.add ec95076_12065_1_432 ec95076_12065_1_431) ec95076_12065_1_126 (ec95076_12065_1_373 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_179) (Nat.mul (nat_lit 8) ec95076_12065_1_244) (ec95076_12065_1_578 q p ec95076_12065_1_61 ec95076_12065_1_179 (nat_lit 425) (ec95076_12065_1_560 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec95076_12065_1_757 q p))) (ec95076_12065_1_573 q p (ec95076_12065_1_362 q p) ec95076_12065_1_244 (nat_lit 8) (ec95076_12065_1_557 q p ec95076_12065_1_21 (ec95076_12065_1_362 q p) ec95076_12065_1_243 (ec95076_12065_1_736 q p))) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_871 q p)

private theorem ec95076_12065_1_876 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_126 (ec95076_12065_1_377 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3784) ec95076_12065_1_98 (ec95076_12065_1_521 q p) (Nat.add ec95076_12065_1_434 ec95076_12065_1_435) ec95076_12065_1_126 (ec95076_12065_1_377 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_177) (Nat.mul (nat_lit 16) ec95076_12065_1_192) (ec95076_12065_1_577 q p ec95076_12065_1_61 ec95076_12065_1_177 (nat_lit 425) (ec95076_12065_1_566 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec95076_12065_1_759 q p))) (ec95076_12065_1_574 q p (ec95076_12065_1_361 q p) ec95076_12065_1_192 (nat_lit 16) (ec95076_12065_1_568 q p ec95076_12065_1_28 (ec95076_12065_1_361 q p) ec95076_12065_1_242 (ec95076_12065_1_735 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_873 q p)

private theorem ec95076_12065_1_877 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_258 ec95076_12065_1_316) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_629 q p) ec95076_12065_1_102 (ec95076_12065_1_374 q p) ec95076_12065_1_258 ec95076_12065_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_629 q p) ec95076_12065_1_61 ec95076_12065_1_235 (nat_lit 2125) (ec95076_12065_1_631 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p))) (ec95076_12065_1_638 q p (ec95076_12065_1_360 q p) ec95076_12065_1_286 (nat_lit 4) (ec95076_12065_1_634 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p))) (ec95076_12065_1_874 q p)

private theorem ec95076_12065_1_878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_214 ec95076_12065_1_274) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_601 q p) ec95076_12065_1_126 (ec95076_12065_1_377 q p) ec95076_12065_1_214 ec95076_12065_1_274 (ec95076_12065_1_614 q p ec95076_12065_1_61 ec95076_12065_1_160 (nat_lit 425) (ec95076_12065_1_607 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115605568)) (ec95076_12065_1_765 q p))) (ec95076_12065_1_619 q p (ec95076_12065_1_361 q p) ec95076_12065_1_249 (nat_lit 16) (ec95076_12065_1_600 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p))) (ec95076_12065_1_876 q p)

private theorem ec95076_12065_1_879 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) ec95076_12065_1_393 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_629 q p) ec95076_12065_1_423 ec95076_12065_1_393 Bool.false Bool.false (ec95076_12065_1_877 q p)

private theorem ec95076_12065_1_880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.mul (Nat.succ (nat_lit 65535)) ec95076_12065_1_384) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_610 q p ec95076_12065_1_384 Bool.false (nat_lit 65535) (ec95076_12065_1_878 q p)

private theorem ec95076_12065_1_881 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) ec95076_12065_1_493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_601 q p) ec95076_12065_1_415 ec95076_12065_1_493 Bool.false Bool.true (ec95076_12065_1_880 q p)

private theorem ec95076_12065_1_882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) (Nat.add ec95076_12065_1_198 ec95076_12065_1_329) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_695 q p) ec95076_12065_1_126 (ec95076_12065_1_373 q p) ec95076_12065_1_198 ec95076_12065_1_329 (ec95076_12065_1_700 q p ec95076_12065_1_61 ec95076_12065_1_162 (nat_lit 425) (ec95076_12065_1_697 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec95076_12065_1_798 q p))) (ec95076_12065_1_698 q p (ec95076_12065_1_362 q p) ec95076_12065_1_269 (nat_lit 8) (ec95076_12065_1_694 q p ec95076_12065_1_50 (ec95076_12065_1_362 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p))) (ec95076_12065_1_875 q p)

private theorem ec95076_12065_1_883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) ec95076_12065_1_413 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_695 q p) (Nat.add ec95076_12065_1_407 ec95076_12065_1_413) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_695 q p) ec95076_12065_1_407 ec95076_12065_1_413 Bool.false Bool.true (ec95076_12065_1_882 q p)

private theorem ec95076_12065_1_884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_629 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_879 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_629 q p) ec95076_12065_1_364 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_629 q p) (ec95076_12065_1_378 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_12065_1_360 q p)) ec95076_12065_1_150 ec95076_12065_1_270 (ec95076_12065_1_631 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_12065_1_768 q p)) (ec95076_12065_1_631 q p ec95076_12065_1_35 (ec95076_12065_1_360 q p) (ec95076_12065_1_491 q p) (ec95076_12065_1_632 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_12065_1_353 q p)).1))

private theorem ec95076_12065_1_885 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_590 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_457 ec95076_12065_1_595) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p (ec95076_12065_1_590 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_462 q p) ec95076_12065_1_363) ec95076_12065_1_457 ec95076_12065_1_595 (ec95076_12065_1_783 q p ec95076_12065_1_135 (ec95076_12065_1_590 q p) (ec95076_12065_1_691 q p) (ec95076_12065_1_819 q p)) (ec95076_12065_1_854 q p)

private theorem ec95076_12065_1_886 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_601 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_881 q p (ec95076_12065_1_610 q p ec95076_12065_1_476 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_601 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec95076_12065_1_361 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_352 q p) ec95076_12065_1_106) ec95076_12065_1_284 ec95076_12065_1_382 (ec95076_12065_1_614 q p (ec95076_12065_1_361 q p) ec95076_12065_1_238 (nat_lit 65536) (ec95076_12065_1_607 q p ec95076_12065_1_11 (ec95076_12065_1_361 q p) ec95076_12065_1_234 (ec95076_12065_1_744 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_601 q p) (ec95076_12065_1_352 q p) ec95076_12065_1_106 ec95076_12065_1_265 ec95076_12065_1_247 (ec95076_12065_1_600 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)) (ec95076_12065_1_668 q p (nat_lit 1048576) (ec95076_12065_1_779 q p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec95076_12065_1_352 q p)).2.1 (ec95076_12065_1_250 q p))))

private theorem ec95076_12065_1_887 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_394 q p) ec95076_12065_1_153 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8532) ec95076_12065_1_91 (ec95076_12065_1_597 q p) (Nat.add ec95076_12065_1_423 ec95076_12065_1_393) (ec95076_12065_1_394 q p) ec95076_12065_1_153 (Nat.mul (nat_lit 4) ec95076_12065_1_175) ec95076_12065_1_272 (ec95076_12065_1_638 q p (ec95076_12065_1_378 q p) ec95076_12065_1_175 (nat_lit 4) (ec95076_12065_1_634 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_12065_1_768 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_12065_1_629 q p) ec95076_12065_1_102 ec95076_12065_1_272 (ec95076_12065_1_638 q p ec95076_12065_1_61 ec95076_12065_1_232 (nat_lit 2125) (ec95076_12065_1_634 q p ec95076_12065_1_4 ec95076_12065_1_61 (ec95076_12065_1_433 q p) (ec95076_12065_1_747 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_884 q p)

private theorem ec95076_12065_1_888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_467 ec95076_12065_1_586) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_787 q p (ec95076_12065_1_462 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_361 q p) ec95076_12065_1_363) ec95076_12065_1_467 ec95076_12065_1_586 (ec95076_12065_1_783 q p ec95076_12065_1_208 (ec95076_12065_1_462 q p) (ec95076_12065_1_741 q p) (ec95076_12065_1_818 q p)) (ec95076_12065_1_856 q p)

private theorem ec95076_12065_1_889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT ec95076_12065_1_100 (ec95076_12065_1_352 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 115605568) ec95076_12065_1_96 (ec95076_12065_1_589 q p) (Nat.add ec95076_12065_1_415 ec95076_12065_1_493) ec95076_12065_1_100 (ec95076_12065_1_352 q p) (Nat.mul (nat_lit 692224) ec95076_12065_1_152) (ec95076_12065_1_123 ec95076_12065_1_56) (ec95076_12065_1_668 q p (nat_lit 692224) (ec95076_12065_1_779 q p)) (ec95076_12065_1_607 q p ec95076_12065_1_56 (ec95076_12065_1_352 q p) (ec95076_12065_1_472 q p) (ec95076_12065_1_605 q p)) (nat_lit 15) (@Eq.refl Bool Bool.true) (ec95076_12065_1_886 q p)

private theorem ec95076_12065_1_890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_176 ec95076_12065_1_172) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_501 q p ec95076_12065_1_100 (ec95076_12065_1_352 q p) ec95076_12065_1_176 ec95076_12065_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_495 q p) ec95076_12065_1_61 ec95076_12065_1_78 (nat_lit 692224) (ec95076_12065_1_494 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2768900)) (ec95076_12065_1_699 q p))) (ec95076_12065_1_498 q p ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)) (ec95076_12065_1_889 q p)

private theorem ec95076_12065_1_891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) ec95076_12065_1_253 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_495 q p) ec95076_12065_1_348 ec95076_12065_1_253 Bool.true Bool.true (ec95076_12065_1_890 q p)

private theorem ec95076_12065_1_892 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_643 ec95076_12065_1_642) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_832 q p (ec95076_12065_1_844 q p)

private theorem ec95076_12065_1_893 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_495 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_891 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_495 q p) ec95076_12065_1_133 Bool.true (nat_lit 692222) (ec95076_12065_1_501 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_495 q p)) (ec95076_12065_1_739 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec95076_12065_1_894 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_262 ec95076_12065_1_319) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_680 q p (ec95076_12065_1_394 q p) ec95076_12065_1_153 ec95076_12065_1_262 ec95076_12065_1_319 (ec95076_12065_1_677 q p (ec95076_12065_1_378 q p) ec95076_12065_1_204 (nat_lit 4) (ec95076_12065_1_674 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556)) (ec95076_12065_1_799 q p))) (ec95076_12065_1_677 q p ec95076_12065_1_61 ec95076_12065_1_264 (nat_lit 2125) (ec95076_12065_1_674 q p ec95076_12065_1_27 ec95076_12065_1_61 (ec95076_12065_1_425 q p) (ec95076_12065_1_794 q p))) (ec95076_12065_1_887 q p)

private theorem ec95076_12065_1_895 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_12065_1_61 (ec95076_12065_1_352 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2768900) ec95076_12065_1_46 (ec95076_12065_1_464 q p) (Nat.add ec95076_12065_1_348 ec95076_12065_1_253) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_93 (ec95076_12065_1_67 ec95076_12065_1_12) (ec95076_12065_1_739 q p) (ec95076_12065_1_494 q p ec95076_12065_1_12 (ec95076_12065_1_352 q p) ec95076_12065_1_215 (ec95076_12065_1_500 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec95076_12065_1_893 q p)

private theorem ec95076_12065_1_896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) ec95076_12065_1_455 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_419 ec95076_12065_1_455) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_678 q p ec95076_12065_1_419 ec95076_12065_1_455 Bool.false Bool.false (ec95076_12065_1_894 q p)

private theorem ec95076_12065_1_897 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_734 ec95076_12065_1_742) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_734 ec95076_12065_1_742 Bool.false Bool.true (ec95076_12065_1_892 q p)

private theorem ec95076_12065_1_898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_652 q p) (Nat.add ec95076_12065_1_155 ec95076_12065_1_277) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_652 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_155 ec95076_12065_1_277 (ec95076_12065_1_648 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_774 q p)) (ec95076_12065_1_751 q p) (ec95076_12065_1_895 q p)

private theorem ec95076_12065_1_899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_641 ec95076_12065_1_626) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_843 q p (ec95076_12065_1_851 q p)

private theorem ec95076_12065_1_900 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_419 ec95076_12065_1_455) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_896 q p (ec95076_12065_1_679 q p ec95076_12065_1_445 Bool.false (nat_lit 255) (ec95076_12065_1_680 q p ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_330 ec95076_12065_1_297 (ec95076_12065_1_674 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)) (ec95076_12065_1_800 q p) ec95076_12065_1_584))

private theorem ec95076_12065_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) ec95076_12065_1_479 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_678 q p ec95076_12065_1_587 ec95076_12065_1_479 Bool.false Bool.true (ec95076_12065_1_900 q p)

private theorem ec95076_12065_1_902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_652 q p) (Nat.add ec95076_12065_1_456 ec95076_12065_1_366) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_652 q p) ec95076_12065_1_456 ec95076_12065_1_366 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_652 q p) (ec95076_12065_1_453 q p) (ec95076_12065_1_398 q p) ec95076_12065_1_222 ec95076_12065_1_371 (ec95076_12065_1_648 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_652 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_167 ec95076_12065_1_277 (ec95076_12065_1_647 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_774 q p)) (ec95076_12065_1_751 q p)) (ec95076_12065_1_404 q p)) (ec95076_12065_1_898 q p)

private theorem ec95076_12065_1_903 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_448 ec95076_12065_1_576) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_827 q p (ec95076_12065_1_860 q p)

private theorem ec95076_12065_1_904 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_673 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_901 q p (ec95076_12065_1_678 q p ec95076_12065_1_354 ec95076_12065_1_342 Bool.false Bool.true (ec95076_12065_1_679 q p ec95076_12065_1_339 Bool.false (nat_lit 3) (ec95076_12065_1_680 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_129 (nat_lit 0) ec95076_12065_1_311 (ec95076_12065_1_681 q p) (ec95076_12065_1_675 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec95076_12065_1_679 q p ec95076_12065_1_327 Bool.true (nat_lit 1868) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_673 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_297 (ec95076_12065_1_681 q p) (ec95076_12065_1_800 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec95076_12065_1_905 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_149 (ec95076_12065_1_623 q p) (Nat.add ec95076_12065_1_456 ec95076_12065_1_366) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_352 q p)) ec95076_12065_1_220 (Nat.mul (nat_lit 2) ec95076_12065_1_278) (ec95076_12065_1_647 q p ec95076_12065_1_13 (ec95076_12065_1_453 q p) ec95076_12065_1_213 (ec95076_12065_1_752 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_652 q p) (ec95076_12065_1_352 q p) ec95076_12065_1_278 (nat_lit 2) (ec95076_12065_1_648 q p ec95076_12065_1_58 (ec95076_12065_1_352 q p) (ec95076_12065_1_518 q p) (ec95076_12065_1_646 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_12065_1_902 q p)

private theorem ec95076_12065_1_906 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_519 q p) ec95076_12065_1_129 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9556) ec95076_12065_1_139 (ec95076_12065_1_654 q p) (Nat.add ec95076_12065_1_587 ec95076_12065_1_479) (ec95076_12065_1_519 q p) ec95076_12065_1_129 (Nat.add ec95076_12065_1_236 ec95076_12065_1_345) (ec95076_12065_1_188 ec95076_12065_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_673 q p) (ec95076_12065_1_378 q p) ec95076_12065_1_369 ec95076_12065_1_236 ec95076_12065_1_345 (ec95076_12065_1_675 q p (nat_lit 1) (ec95076_12065_1_378 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556)) (ec95076_12065_1_799 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_673 q p) ec95076_12065_1_358 ec95076_12065_1_338 (nat_lit 64) (ec95076_12065_1_675 q p ec95076_12065_1_84 ec95076_12065_1_358 (ec95076_12065_1_538 q p) (ec95076_12065_1_672 q p)))) (ec95076_12065_1_674 q p ec95076_12065_1_41 ec95076_12065_1_129 (ec95076_12065_1_489 q p) (ec95076_12065_1_760 q p)) (nat_lit 3) (@Eq.refl Bool Bool.true) (ec95076_12065_1_904 q p)

private theorem ec95076_12065_1_907 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_12065_1_61 (ec95076_12065_1_380 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_12065_1_61 (ec95076_12065_1_380 q p)) ec95076_12065_1_129 (ec95076_12065_1_519 q p) (ec95076_12065_1_53 (nat_lit 64) ec95076_12065_1_61 (ec95076_12065_1_365 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec95076_12065_1_906 q p)

private theorem ec95076_12065_1_908 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_12065_1_380 q p) ec95076_12065_1_61 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec95076_12065_1_61 (ec95076_12065_1_380 q p) (ec95076_12065_1_907 q p)

private theorem ec95076_12065_1_909 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add ec95076_12065_1_320 ec95076_12065_1_141) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_664 q p (ec95076_12065_1_380 q p) ec95076_12065_1_61 ec95076_12065_1_320 ec95076_12065_1_141 (ec95076_12065_1_666 q p (ec95076_12065_1_365 q p) ec95076_12065_1_287 (nat_lit 18446744073709551616) (ec95076_12065_1_662 q p ec95076_12065_1_43 (ec95076_12065_1_365 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p))) (ec95076_12065_1_797 q p) (ec95076_12065_1_908 q p)

private theorem ec95076_12065_1_910 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec95076_12065_1_379) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_665 q p ec95076_12065_1_379 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_909 q p)

private theorem ec95076_12065_1_911 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) ec95076_12065_1_496 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add ec95076_12065_1_414 ec95076_12065_1_496) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_667 q p ec95076_12065_1_414 ec95076_12065_1_496 Bool.true Bool.true (ec95076_12065_1_910 q p)

private theorem ec95076_12065_1_912 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec95076_12065_1_453 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec95076_12065_1_352 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_64 (ec95076_12065_1_453 q p) (ec95076_12065_1_352 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_12065_1_80 (ec95076_12065_1_622 q p) (Nat.add ec95076_12065_1_211 ec95076_12065_1_527) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_453 q p) (nat_lit 0) (ec95076_12065_1_105 ec95076_12065_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_12065_1_650 q p)) (ec95076_12065_1_645 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_656 q p ec95076_12065_1_211 ec95076_12065_1_527 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_650 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_137 (ec95076_12065_1_655 q p) (ec95076_12065_1_653 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_12065_1_775 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec95076_12065_1_656 q p ec95076_12065_1_315 ec95076_12065_1_460 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_650 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_352 q p) (nat_lit 0) ec95076_12065_1_279 (ec95076_12065_1_655 q p) (ec95076_12065_1_653 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p)) (ec95076_12065_1_250 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_12065_1_650 q p) (ec95076_12065_1_398 q p) (ec95076_12065_1_453 q p) ec95076_12065_1_368 ec95076_12065_1_231 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_12065_1_650 q p) ec95076_12065_1_61 (ec95076_12065_1_352 q p) ec95076_12065_1_148 ec95076_12065_1_290 (ec95076_12065_1_645 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_12065_1_775 q p)) (ec95076_12065_1_645 q p ec95076_12065_1_52 (ec95076_12065_1_352 q p) (ec95076_12065_1_516 q p) (ec95076_12065_1_644 q p))) (ec95076_12065_1_653 q p ec95076_12065_1_20 (ec95076_12065_1_453 q p) ec95076_12065_1_229 (ec95076_12065_1_750 q p)) (ec95076_12065_1_404 q p))))) (ec95076_12065_1_905 q p)

private theorem ec95076_12065_1_913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_703 ec95076_12065_1_740) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_853 q p (ec95076_12065_1_870 q p)

private theorem ec95076_12065_1_914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add ec95076_12065_1_349 ec95076_12065_1_209) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_730 q p (ec95076_12065_1_380 q p) ec95076_12065_1_61 ec95076_12065_1_349 ec95076_12065_1_209 (ec95076_12065_1_729 q p (ec95076_12065_1_365 q p) ec95076_12065_1_336 (nat_lit 18446744073709551616) (ec95076_12065_1_727 q p ec95076_12065_1_83 (ec95076_12065_1_365 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p))) (ec95076_12065_1_809 q p) (ec95076_12065_1_908 q p)

private theorem ec95076_12065_1_915 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) ec95076_12065_1_639 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.add ec95076_12065_1_440 ec95076_12065_1_639) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_731 q p ec95076_12065_1_440 ec95076_12065_1_639 Bool.true Bool.true (ec95076_12065_1_914 q p)

private theorem ec95076_12065_1_916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_771 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_763 ec95076_12065_1_771) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_763 ec95076_12065_1_771 Bool.false Bool.true (ec95076_12065_1_913 q p)

private theorem ec95076_12065_1_917 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_669 ec95076_12065_1_722) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_669 ec95076_12065_1_722 Bool.false Bool.false (ec95076_12065_1_791 q p ec95076_12065_1_663 Bool.false (nat_lit 31) (ec95076_12065_1_789 q p (ec95076_12065_1_89 q p) (ec95076_12065_1_362 q p) ec95076_12065_1_511 ec95076_12065_1_487 (ec95076_12065_1_792 q p (ec95076_12065_1_44 q p) ec95076_12065_1_503 (nat_lit 4) (ec95076_12065_1_783 q p ec95076_12065_1_344 (ec95076_12065_1_44 q p) (ec95076_12065_1_764 q p) (ec95076_12065_1_813 q p))) (ec95076_12065_1_785 q p ec95076_12065_1_325 (ec95076_12065_1_362 q p) (ec95076_12065_1_756 q p) (ec95076_12065_1_816 q p)) (ec95076_12065_1_303 q p))) (ec95076_12065_1_899 q p)

private theorem ec95076_12065_1_918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_467 ec95076_12065_1_586) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_888 q p (ec95076_12065_1_912 q p)

private theorem ec95076_12065_1_919 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ (nat_lit 31)) ec95076_12065_1_683) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p ec95076_12065_1_683 Bool.false (nat_lit 31) (ec95076_12065_1_918 q p)

private theorem ec95076_12065_1_920 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_670 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_685 ec95076_12065_1_670) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_685 ec95076_12065_1_670 Bool.false Bool.true (ec95076_12065_1_919 q p)

private theorem ec95076_12065_1_921 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_685 ec95076_12065_1_670) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_920 q p (ec95076_12065_1_903 q p)

private theorem ec95076_12065_1_922 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_754 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_743 ec95076_12065_1_754) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_743 ec95076_12065_1_754 Bool.true Bool.false (ec95076_12065_1_921 q p)

private theorem ec95076_12065_1_923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_743 ec95076_12065_1_754) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_922 q p (ec95076_12065_1_917 q p)

private theorem ec95076_12065_1_924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) ec95076_12065_1_804 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.add ec95076_12065_1_795 ec95076_12065_1_804) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_788 q p ec95076_12065_1_795 ec95076_12065_1_804 Bool.true Bool.true (ec95076_12065_1_923 q p)

private theorem ec95076_12065_1_925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_726 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_729 q p

private theorem ec95076_12065_1_926 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_719 q p

private theorem ec95076_12065_1_927 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_710 q p

private theorem ec95076_12065_1_928 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_708 q p

private theorem ec95076_12065_1_931 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_661 q p

private theorem ec95076_12065_1_932 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_712 q p

private theorem ec95076_12065_1_934 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) ec95076_12065_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_807 q p

private theorem ec95076_12065_1_935 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_47 ec95076_12065_1_375 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_801 q p

private theorem ec95076_12065_1_937 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_79 ec95076_12065_1_530 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_777 q p

private theorem ec95076_12065_1_938 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12259964326927113589125711584710181102159796136776302592) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12259964326927113589125711584710181102159796136776302592) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12259964326927113589125711584710181102159796136776302592) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_88 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_662 q p

private theorem ec95076_12065_1_939 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) ec95076_12065_1_43 (ec95076_12065_1_514 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_755 q p

private theorem ec95076_12065_1_941 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_13 (ec95076_12065_1_594 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_803 q p

private theorem ec95076_12065_1_944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_697 q p

private theorem ec95076_12065_1_948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_97 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_694 q p

private theorem ec95076_12065_1_949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_12065_1_453 q p) (ec95076_12065_1_365 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_548 q p

private theorem ec95076_12065_1_950 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_714 q p

private theorem ec95076_12065_1_951 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_709 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_713 q p

private theorem ec95076_12065_1_952 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_727 q p

private theorem ec95076_12065_1_953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_42 (ec95076_12065_1_630 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_806 q p

private theorem ec95076_12065_1_954 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_178 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_706 q p

private theorem ec95076_12065_1_955 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_718 q p

private theorem ec95076_12065_1_956 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_784 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_791 q p

private theorem ec95076_12065_1_957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p) ec95076_12065_1_94 (ec95076_12065_1_704 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_715 q p

private theorem ec95076_12065_1_958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_665 q p

private theorem ec95076_12065_1_959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 664613997892458157812832414654791680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 664613997892458157812832414654791680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 664613997892458157812832414654791680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_147 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_724 q p

private theorem ec95076_12065_1_960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) ec95076_12065_1_178 (ec95076_12065_1_701 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_705 q p

private theorem ec95076_12065_1_961 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) ec95076_12065_1_83 (ec95076_12065_1_696 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_796 q p

private theorem ec95076_12065_1_963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) ec95076_12065_1_50 (ec95076_12065_1_640 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_770 q p

private theorem ec95076_12065_1_967 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_726 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_732 q p

private theorem ec95076_12065_1_968 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec95076_12065_1_94 (ec95076_12065_1_704 q p)) (ec95076_12065_1_453 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_12065_1_94 ec95076_12065_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_802 q p

private theorem ec95076_12065_1_969 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_660 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_12065_1_660 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_664 q p

private theorem ec95076_12065_1_970 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_12065_1_709 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_12065_1_711 q p

private theorem ec95076_12065_1_973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_12065_1_929 q p) (ec95076_12065_1_930 q p) h

private theorem ec95076_12065_1_974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_929 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_31 q p ec95076_12065_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1 (ec95076_12065_1_973 q p h)

private theorem ec95076_12065_1_975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_930 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec95076_12065_1_929 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_12065_1_930 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_973 q p h) ((ec95076_12065_1_300 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_465 (ec95076_12065_1_8 q p) ec95076_12065_1_811 (ec95076_12065_1_24 q p)))

private theorem ec95076_12065_1_976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 10384) ec95076_12065_1_390 (ec95076_12065_1_778 q p) (Nat.add ec95076_12065_1_795 ec95076_12065_1_804) (ec95076_12065_1_924 q p (ec95076_12065_1_916 q p (ec95076_12065_1_897 q p (ec95076_12065_1_788 q p ec95076_12065_1_637 ec95076_12065_1_688 Bool.true Bool.false (ec95076_12065_1_956 q p ec95076_12065_1_627 Bool.true (nat_lit 31) (ec95076_12065_1_834 q p (ec95076_12065_1_975 q p h))) (ec95076_12065_1_956 q p ec95076_12065_1_686 Bool.false (nat_lit 31) (ec95076_12065_1_885 q p (ec95076_12065_1_64 (ec95076_12065_1_929 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_974 q p h) (ec95076_12065_1_149 (ec95076_12065_1_704 q p) (Nat.add ec95076_12065_1_461 ec95076_12065_1_386) (ec95076_12065_1_929 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_12065_1_971 q p)) ec95076_12065_1_167 (Nat.mul (nat_lit 2) ec95076_12065_1_222) (ec95076_12065_1_955 q p (nat_lit 1) (ec95076_12065_1_929 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_941 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_942 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_222 (nat_lit 2) (ec95076_12065_1_926 q p ec95076_12065_1_13 (ec95076_12065_1_971 q p) (ec95076_12065_1_594 q p) (ec95076_12065_1_780 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_12065_1_942 q p) ec95076_12065_1_461 ec95076_12065_1_386 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_942 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_943 q p) ec95076_12065_1_155 ec95076_12065_1_387 (ec95076_12065_1_926 q p (nat_lit 1) (ec95076_12065_1_929 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec95076_12065_1_941 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_942 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_962 q p) ec95076_12065_1_220 ec95076_12065_1_277 (ec95076_12065_1_968 q p) (ec95076_12065_1_955 q p ec95076_12065_1_58 (ec95076_12065_1_962 q p) (ec95076_12065_1_936 q p) (ec95076_12065_1_957 q p))) (ec95076_12065_1_949 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_12065_1_942 q p) (ec95076_12065_1_962 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_278 ec95076_12065_1_220 (ec95076_12065_1_926 q p ec95076_12065_1_58 (ec95076_12065_1_962 q p) (ec95076_12065_1_936 q p) (ec95076_12065_1_957 q p)) (ec95076_12065_1_968 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12259964326927113589125711584710181102159796136776302592) ec95076_12065_1_88 (ec95076_12065_1_636 q p) (Nat.add ec95076_12065_1_414 ec95076_12065_1_496) (ec95076_12065_1_962 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_119 ec95076_12065_1_43) (ec95076_12065_1_108 ec95076_12065_1_16) (ec95076_12065_1_931 q p ec95076_12065_1_43 (ec95076_12065_1_962 q p) (ec95076_12065_1_514 q p) (ec95076_12065_1_659 q p)) (ec95076_12065_1_938 q p ec95076_12065_1_16 (ec95076_12065_1_971 q p) ec95076_12065_1_206 (ec95076_12065_1_939 q p)) (nat_lit 340282366920938463463374607431768211455) (@Eq.refl Bool Bool.true) Bool.true (ec95076_12065_1_911 q p (ec95076_12065_1_667 q p ec95076_12065_1_412 ec95076_12065_1_301 Bool.true Bool.true (ec95076_12065_1_958 q p ec95076_12065_1_383 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_969 q p ec95076_12065_1_128 (ec95076_12065_1_966 q p) ec95076_12065_1_224 ec95076_12065_1_273 (ec95076_12065_1_666 q p ec95076_12065_1_61 ec95076_12065_1_144 (nat_lit 166153499473114484112975882535043071) (ec95076_12065_1_938 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12259964326927113589125711584710181102159796136776302592)) (ec95076_12065_1_776 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_945 q p) (ec95076_12065_1_971 q p) ec95076_12065_1_190 (nat_lit 18446744073709551616) (ec95076_12065_1_931 q p ec95076_12065_1_16 (ec95076_12065_1_971 q p) ec95076_12065_1_206 (ec95076_12065_1_939 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 664613997892458157812832414654791680) ec95076_12065_1_147 (ec95076_12065_1_720 q p) (Nat.add ec95076_12065_1_440 ec95076_12065_1_639) ec95076_12065_1_128 (ec95076_12065_1_966 q p) (Nat.mul (nat_lit 166153499473114484112975882535043071) ec95076_12065_1_209) (Nat.mul (nat_lit 18446744073709551616) ec95076_12065_1_310) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_12065_1_933 q p) ec95076_12065_1_61 ec95076_12065_1_209 (nat_lit 166153499473114484112975882535043071) (ec95076_12065_1_809 q p)) (ec95076_12065_1_925 q p (ec95076_12065_1_971 q p) ec95076_12065_1_310 (nat_lit 18446744073709551616) (ec95076_12065_1_952 q p ec95076_12065_1_42 (ec95076_12065_1_971 q p) (ec95076_12065_1_947 q p) (ec95076_12065_1_961 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_915 q p (ec95076_12065_1_731 q p ec95076_12065_1_426 ec95076_12065_1_522 Bool.true Bool.false (ec95076_12065_1_967 q p ec95076_12065_1_397 Bool.true (nat_lit 18446744073709551615) (ec95076_12065_1_730 q p ec95076_12065_1_107 (ec95076_12065_1_929 q p) ec95076_12065_1_281 ec95076_12065_1_267 (ec95076_12065_1_925 q p ec95076_12065_1_61 ec95076_12065_1_221 (nat_lit 9007199254740992) (ec95076_12065_1_952 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664613997892458157812832414654791680)) (ec95076_12065_1_808 q p))) (ec95076_12065_1_959 q p ec95076_12065_1_15 (ec95076_12065_1_929 q p) ec95076_12065_1_205 (ec95076_12065_1_953 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec95076_12065_1_929 q p) ec95076_12065_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec95076_12065_1_929 q p) ec95076_12065_1_107) (ec95076_12065_1_965 q p) ec95076_12065_1_446 (ec95076_12065_1_53 (nat_lit 53) (ec95076_12065_1_929 q p) ec95076_12065_1_61 (ec95076_12065_1_974 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3460) ec95076_12065_1_178 (ec95076_12065_1_701 q p) (Nat.add ec95076_12065_1_520 ec95076_12065_1_507) ec95076_12065_1_446 (ec95076_12065_1_965 q p) (Nat.add ec95076_12065_1_276 ec95076_12065_1_332) (ec95076_12065_1_180 ec95076_12065_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_964 q p) ec95076_12065_1_129 ec95076_12065_1_370 ec95076_12065_1_276 ec95076_12065_1_332 (ec95076_12065_1_954 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_935 q p)) (ec95076_12065_1_970 q p ec95076_12065_1_358 ec95076_12065_1_313 (nat_lit 53) (ec95076_12065_1_954 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_937 q p)))) (ec95076_12065_1_928 q p ec95076_12065_1_79 (ec95076_12065_1_965 q p) ec95076_12065_1_530 (ec95076_12065_1_960 q p)) (nat_lit 7) (@Eq.refl Bool Bool.true) (ec95076_12065_1_950 q p ec95076_12065_1_520 ec95076_12065_1_507 Bool.false Bool.true (ec95076_12065_1_950 q p ec95076_12065_1_341 ec95076_12065_1_436 Bool.false Bool.false (ec95076_12065_1_932 q p ec95076_12065_1_317 Bool.false (nat_lit 7) (ec95076_12065_1_951 q p ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_283 (nat_lit 0) (ec95076_12065_1_928 q p ec95076_12065_1_18 ec95076_12065_1_129 ec95076_12065_1_199 (ec95076_12065_1_935 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_12065_1_964 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec95076_12065_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec95076_12065_1_932 q p ec95076_12065_1_399 Bool.false (nat_lit 423) (ec95076_12065_1_951 q p ec95076_12065_1_358 ec95076_12065_1_61 ec95076_12065_1_312 ec95076_12065_1_207 (ec95076_12065_1_928 q p ec95076_12065_1_47 ec95076_12065_1_358 ec95076_12065_1_375 (ec95076_12065_1_937 q p)) (ec95076_12065_1_934 q p) ec95076_12065_1_584))) (ec95076_12065_1_950 q p ec95076_12065_1_454 ec95076_12065_1_261 Bool.true Bool.true (ec95076_12065_1_927 q p ec95076_12065_1_126 (ec95076_12065_1_940 q p) ec95076_12065_1_271 ec95076_12065_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_12065_1_964 q p) ec95076_12065_1_61 ec95076_12065_1_194 (nat_lit 425) (ec95076_12065_1_928 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460)) (ec95076_12065_1_805 q p))) (ec95076_12065_1_970 q p (ec95076_12065_1_965 q p) ec95076_12065_1_335 (nat_lit 8) (ec95076_12065_1_954 q p ec95076_12065_1_79 (ec95076_12065_1_965 q p) ec95076_12065_1_530 (ec95076_12065_1_960 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1764) ec95076_12065_1_97 (ec95076_12065_1_690 q p) (Nat.add ec95076_12065_1_407 ec95076_12065_1_413) ec95076_12065_1_126 (ec95076_12065_1_940 q p) (Nat.mul (nat_lit 425) ec95076_12065_1_157) (Nat.mul (nat_lit 8) ec95076_12065_1_248) (ec95076_12065_1_698 q p ec95076_12065_1_61 ec95076_12065_1_157 (nat_lit 425) (ec95076_12065_1_948 q p (nat_lit 1) ec95076_12065_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec95076_12065_1_798 q p))) (ec95076_12065_1_700 q p (ec95076_12065_1_965 q p) ec95076_12065_1_248 (nat_lit 8) (ec95076_12065_1_944 q p ec95076_12065_1_7 (ec95076_12065_1_965 q p) ec95076_12065_1_197 (ec95076_12065_1_963 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_12065_1_883 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_12065_1_946 q p) ec95076_12065_1_385 Bool.true (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_12065_1_946 q p) (ec95076_12065_1_972 q p) (ec95076_12065_1_965 q p) ec95076_12065_1_293 ec95076_12065_1_227 (ec95076_12065_1_944 q p ec95076_12065_1_50 (ec95076_12065_1_972 q p) (ec95076_12065_1_640 q p) (ec95076_12065_1_693 q p)) (ec95076_12065_1_948 q p ec95076_12065_1_7 (ec95076_12065_1_965 q p) ec95076_12065_1_197 (ec95076_12065_1_963 q p)) (ec95076_12065_1_975 q p h)))))) (ec95076_12065_1_927 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_207 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_964 q p)) (ec95076_12065_1_934 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))) (ec95076_12065_1_967 q p ec95076_12065_1_509 Bool.false (nat_lit 18446744073709551615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_12065_1_933 q p) (ec95076_12065_1_929 q p) (ec95076_12065_1_943 q p) ec95076_12065_1_298 ec95076_12065_1_451 (ec95076_12065_1_952 q p ec95076_12065_1_15 (ec95076_12065_1_929 q p) ec95076_12065_1_205 (ec95076_12065_1_953 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_12065_1_933 q p) (ec95076_12065_1_971 q p) (ec95076_12065_1_962 q p) ec95076_12065_1_307 ec95076_12065_1_333 (ec95076_12065_1_959 q p ec95076_12065_1_42 (ec95076_12065_1_971 q p) (ec95076_12065_1_947 q p) (ec95076_12065_1_961 q p)) (ec95076_12065_1_959 q p ec95076_12065_1_83 (ec95076_12065_1_962 q p) (ec95076_12065_1_696 q p) (ec95076_12065_1_728 q p))) (ec95076_12065_1_949 q p)))))))) (ec95076_12065_1_958 q p ec95076_12065_1_225 Bool.true (nat_lit 3064991081731777716716694054300618330343990096948101119) (ec95076_12065_1_969 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_12065_1_61 (nat_lit 0) ec95076_12065_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_12065_1_945 q p)) (ec95076_12065_1_797 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem buffer_paid (h : P ∈ l.buffer i) : l.aff i P + p.zeta ≤ p.B ^ 4 :=
  le_trans (add_le_add h.2 le_rfl) (by 
                                         exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_12065_1_585 q p) (ec95076_12065_1_356 q p)) (ec95076_12065_1_976 q p)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Grades
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Graded congruence

`Deep p x f` says all lanes of the formal vector `x` have depth `f` (units c).

Two useful families of such predicates:
* `High p x S`: depth at least B⁴ on S.
* `l.Tight i x S`: depth at least the affine function for tangent `l`
  in degree `i`, plus precision ζ off S. In particular `S = Set.univ`
  gives the graded component and `S = ∅` its negligible subspace.

We never form quotient rings or actual spectra. Instead use congruence
`l.Cong i x y` in the graded component modulo negligible vectors. Track
possible shallowness via `S`: multiplication adds these sets; `High` allows
cutting them down, sometimes to `∅`, by the maximum rule.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable {x y z : Vec D n} {f g : Plane → ℝ}

namespace Deep

theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ i ∈ s, Deep p (x i) f) : Deep p (∑ i ∈ s, x i) f := by
  intro a
  rw [Finset.sum_apply]
  exact Depth.sum fun i hi => h i hi a

theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le

end Deep

variable {S T U : Set Plane} {P : Plane}

namespace High

theorem restrict (hx : High p x S) (h : T ⊆ S) : High p x T :=
  hx.high fun _ ht => (cap_on (h ht)).ge

theorem mul (hx : High p x S) (hy : High p y T)
    (h : ∀ P Q, P + Q ∈ U → P ∈ S ∨ Q ∈ T) : High p (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hu : P + Q ∈ U
  · rw [cap_on hu]
    rcases h P Q hu with hs | ht
    · rw [cap_on hs]
      exact le_add_of_nonneg_right cap_nonneg
    · rw [cap_on ht]
      exact le_add_of_nonneg_left cap_nonneg
  · rw [cap_off hu]
    exact add_nonneg cap_nonneg cap_nonneg

end High

variable {i j : ℕ}

theorem ask_off (h : P ∉ S) : l.ask i S P = l.aff i P + p.zeta := ite_eq_right h

theorem aff_le_ask : l.aff i P ≤ l.ask i S P := by
  unfold ask
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.zeta_pos.le

namespace Tight

theorem enlarge (hx : l.Tight i x S) (h : S ⊆ T) : l.Tight i x T := by
  refine hx.mono fun P => ?_
  by_cases ht : P ∈ T
  · rw [ask_on ht]
    exact aff_le_ask
  · rw [ask_off (mt (@h P) ht)]
    exact ask_le

theorem univ (hx : l.Tight i x S) : l.Tight i x Set.univ :=
  hx.enlarge (Set.subset_univ _)

theorem sub (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x - y) S :=
  Deep.sub hx hy

/-- Cut the possible shallowness set down when an alternative expression
gives high depth on the points to remove. -/
theorem cut (hx : l.Tight i x S) (hx' : High p x T)
    (h : ∀ P ∈ S, P ∉ U → P ∈ T ∧ l.aff i P + p.zeta ≤ p.B ^ 4) :
    l.Tight i x U := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · by_cases hu : P ∈ U
    · rw [ask_on hu]
      exact le_max_of_le_left aff_le_ask
    obtain ⟨ht, hle⟩ := h P hs hu
    rw [cap_on ht]
    exact le_max_of_le_right (ask_le.trans hle)
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

end Tight

/-- Patch two localized expressions when they agree to high depth on the
entire region of possible shallowness. -/
theorem Tight.patch (hx : l.Tight i x S) (hy : l.Tight i y S)
    (h : ∀ P ∈ S, l.aff i P + p.zeta ≤ p.B ^ 4) (hdiff : High p (x - y) S) :
    l.Cong i x y :=
  ⟨hx.univ, (hx.sub hy).cut hdiff fun P hs _ => ⟨hs, h P hs⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

Additionally, we arrange that both pieces preserve any bin wall bound
(of a particular form; there are only finitely many bins). This is used
in the multiplication argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

variable (D)

variable {D}

namespace Ready

theorem tight (hx : Ready p D i x) : l.Tight i (l.rep D i x) (l.zone i) :=
  ((exists_rep l D i x).choose_spec hx).1

theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1

/-! ## Linear relations -/

end Ready

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Action
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controller operations

The permutation action respects congruences. Modulo the graded ideal,
it also commutes with taking representatives: here we match near the
tangent using a buffer to absorb the controller's small horizontal
perturbation.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

theorem act_lift (π : E → Equiv.Perm (Fin n)) (x : Sig n E (ZMod q)) :
    act D π (lift D x) = lift D (scramble π x) :=
  (map_scramble ..).symm

variable {π : E → Equiv.Perm (Fin n)} {i : ℕ} {x y : Vec D n}

namespace PermWall

theorem high (h : PermWall p D π) (j : Fin n) : High p (col D π j) (ctrlZone p)ᶜ :=
  (h j).high fun _ hP => le_of_not_gt hP

end PermWall

private theorem act_eq :
    act D π x = ∑ j, col D π j * (fun _ => x j) := by
  funext a
  rw [Finset.sum_apply]
  exact scrambleOver_apply ..

private theorem high_buffer (hi : 1 ≤ i) (hx : High p x (l.strip i))
    (h : PermWall p D π) : High p (act D π x) (l.buffer i) := by
  rw [act_eq]
  refine Deep.sum fun j _ =>
    (h.high j).mul (T := l.strip i) (fun _ => hx j) fun P Q hm => ?_
  by_cases hc : P ∈ ctrlZone p
  · exact Or.inr (buffer_shift hi hc hm)
  · exact Or.inl hc

theorem Ready.action_q846_oai (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (hy : Ready p D i (scramble π x)) (h : PermWall p D π) :
    l.Cong i (l.rep D i (scramble π x)) (act D π (l.rep D i x)) := by
  refine ((hy.tight l).enlarge (zone_buffer_q846 hx.pos hx.le)).patch
    ((hx.tight l).action_q846 h fun _ hc _ => ctrl_add_buffer_q846 hx.pos hx.le hc)
    (fun _ => buffer_paid) ?_
  simpa only [rem, map_sub, act_lift, sub_sub_sub_cancel_left] using
    (high_buffer hx.pos (hx.rem_high l) h).sub ((hy.rem_high l).restrict buffer_strip)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready.action_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready.action_q846_oai
