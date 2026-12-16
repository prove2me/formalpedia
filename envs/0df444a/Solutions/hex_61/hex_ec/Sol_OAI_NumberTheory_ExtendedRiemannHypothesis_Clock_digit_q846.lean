-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.digit_q846
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:37:01.153278+00:00
-- url     : https://prove2.me/submissions/33ce76d3-0a14-4b6d-9bd0-2d0c508b333f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Definitions.hex_ca.hex_60.Def_OAIQ846ER043
import Theorems.hex_21.hex_63.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_exists_grid_q846
import Theorems.hex_87.hex_4d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_output_times_q846
import Theorems.hex_e6.hex_ac.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_step_rigid_q846
import Theorems.hex_17.hex_77.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_tiny_letter_q846
import Theorems.hex_14.hex_dd.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_tiny_q846
import Theorems.hex_17.hex_2c.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Grid_peel_q846
import Theorems.hex_1c.hex_86.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Grid_speed_q846
import Theorems.hex_ac.hex_0c.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_rates_q846
import Theorems.hex_43.hex_19.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_digit_q846
import Theorems.hex_76.hex_39.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_bits_thm_q846
import Theorems.hex_49.hex_f9.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_formulaThm_q846
import Theorems.hex_2f.hex_2f.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_realization_q846
import Theorems.hex_2b.hex_ac.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Momentum_clockHoriz_of_q846
import Theorems.hex_e9.hex_b9.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Momentum_stable_clockHoriz_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Transfer_SpectralAlgebra
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working with virtual spectral algebras

Basic API for the algebra axioms (`SpectralAlgebra`, r:axioms).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra

open Set

variable {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
  {x y : A} {i j : ℕ} {P : Momentum}

lemma pass_tau (x : A) (P : Momentum) : A.Pass (A.tau x P) x P :=
  open scoped Classical in Nat.findGreatest_spec (P := (A.Pass · x P))
    (Nat.zero_le m) (A.pass_bot x P)

variable {A}

lemma Pass.of_le (h : A.Pass j x P) (hle : i ≤ j) : A.Pass i x P :=
  fun hp => h (A.spec_mono hle hp)

lemma Pass.smul (hx : A.Pass i x P) (c : k) : A.Pass i (c • x) P :=
  fun hp => hx (A.spec_smul_subset i c x hp)

lemma Pass.le_tau (hx : A.Pass i x P) (hi : i ≤ m) : i ≤ A.tau x P :=
  open scoped Classical in Nat.le_findGreatest hi hx

variable (A)

lemma tau_lt (h : P ∈ A.spec i x) : A.tau x P < i :=
  lt_of_not_ge fun hle => (A.pass_tau x P).of_le hle h

/-- Failure of tag `i` on a product is witnessed by a momentum splitting across which
the factors' passed tags would be inadequate to force it. -/
lemma spec_mul (h : P ∈ A.spec i (x * y)) :
    ∃ X ∈ A.spec m x, ∃ Y ∈ A.spec m y,
      X.SumsTo Y P ∧ max (A.tau x X) (A.tau y Y) < i ∧
      (X ≠ 0 ∨ Y ≠ 0 → A.tau x X + A.tau y Y < i) := by
  obtain ⟨X,Y,a,b,hp,hx,hy,ha,hb,hadd⟩ := A.product h
  have hxa := Nat.lt_succ_iff.mp (A.tau_lt hx)
  have hyb := Nat.lt_succ_iff.mp (A.tau_lt hy)
  exact ⟨_, A.spec_subset_last _ hx, _, A.spec_subset_last _ hy, hp,
    by omega, fun hn => (add_le_add hxa hyb).trans_lt (hadd hn)⟩

lemma pass_mul_of_forall (h :
    ∀ X ∈ A.spec m x, ∀ Y ∈ A.spec m y, X.SumsTo Y P →
      i ≤ max (A.tau x X) (A.tau y Y) ∨
      ((X ≠ 0 ∨ Y ≠ 0) ∧ i ≤ A.tau x X + A.tau y Y)) :
    A.Pass i (x * y) P := by
  intro hp
  obtain ⟨X,hx,Y,hy,hp',hi,hi'⟩ := A.spec_mul hp
  rcases h X hx Y hy hp' with hmax | ⟨hne, hadd⟩
  · exact hi.not_ge hmax
  · exact (hi' hne).not_ge hadd

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Params
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Params

variable (p : Params)

/-- Shorthand to pass all lower bounds to `scl`. -/
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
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

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Natural
variable (m n : ℕ)

theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
end Natural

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Geometry_Axis
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

lemma plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa [real_inner_self_eq_norm_sq, ← sq] using plane_inner x x

@[simp] lemma norm_axis : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp
  nlinarith [norm_nonneg axis]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

/-! ## Label changes and site changes -/

theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Pure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}

/-! ## Extending a local function -/

/-- If a signal is held in a comap, extend it to a signal on the original view. -/
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dite_eq_left hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {T U : X → K}

theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]

end Monoid

/-- Equality between quantities computable locally in each component. -/
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Push
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward and expansion identities
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

end

section
variable [CommSemiring K]

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

end


/-! ## Expansion -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_Restrictions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.lot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction calculus on views

In particular the key principle: presenting a tensor via a comap
view is equivalent to pushing the coefficients forward via fiber
sums. Consequently instead of working on the canonical expansion,
one may use *any* expansion on a layout inducing the same local
relations, with the same push-forward recipe.

We work first at the level of restrictions with local kernels over a
specified subring. This is useful throughout, including to exhibit
algebraic degenerations over a field extension. Reindexings,
duplications etc. work over any subring, thus also give price
inequalities for any of our prices.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y Z K : Type} [CommRing K]

/-- Apply a kernel that may depend on the input summand, provided
it uses only the corresponding local information. -/
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm

/-- Present a tensor on one layout or another. If the first layout
can locally decode the second, the second expansion is a local image. -/
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y Z K : Type} [CommRing K]

section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}

/-- Any realization restricts to the canonical one. -/
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

/-- Group terms according to an arbitrary function. -/
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_View_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pricing views

Restriction, reindexing, products, expansion, and basic values.

The restrictions here use kernels pure over a subring.
For a mixed classical/tensor system one may append outputs of a
pure kernel into layout-indexed labels; see `Price.cost_append`,
`Price.cost_kernel`. One may group arbitrarily many assignments
via a local function and add their coefficients; see
`Price.cost_push`. The case of perfect local coding in both
directions becomes simply `Price.cost_comap`. These operations
combine to avoid explicit manipulations with layouts and local
linear maps.

For converting to/from the bare `Price` API:
* Represent a layout-based tensor as a view: `Price.cost_view`.
* Represent a view on any layout via padding: `Price.cost_realize`.
* Collapse or change sites and pad at once: `Price.cost_map`.
* The latter also gives a fixed tensor to vary with site placement.

All apply directly to thermal or cold prices; many also work
for prices on abstract sites.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Price

open View

variable (p : Price W v)

/-! ## Basic reindexing -/

section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}

theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h

theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)

theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)

theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])

end

/-! ## Realizations and placement -/

/-! ## Kernels -/

/-! ## Basic values -/

/-! ## Products -/

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Expr
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operator formulas

For the ERH high-digit upgrade, one must evaluate certain polarized slope-window
coefficients by *small computations*. These coefficients act on a vector indexed by a
finite type of angular cells. The elementary operations are integer linear combinations,
selection of component blocks, and application of a "letter" matrix.

This file defines formulas corresponding to computations, with a direct interpretation
as matrices over a ring (e.g. endomorphisms of an additive group). The data beyond the
matrix itself are important; in application the operations have to be performed over
algebraic integers, using fan splits that need not be linear. A formula is a tree, rather
than a DAG; the constructions will tolerate the cost of duplicating intermediate
computations, provided they are suitably balanced.

## Notation

* `Expr C L`: formulas for cells `C` and letter alphabet `L`.
* `Expr.eval T f`: matrix interpretation of `f` when the letters are matrices `T`.
* `Expr.mass`, `Expr.deg`, `Expr.leaves`: costs for widths and split counts.
* `Expr.Forces`: witness that every contributing path contains a block with a property.
* `Expr.Homogeneous`: witness of homogeneous weighted degree, with scaling lemma.

Comparison with paper ERH § "Evaluating windows on vectors":
here paths go from root **operation** to inputs when viewing an expression recursively,
but from input to output in the actual vector computation. More precisely, the paths
for tracking costs follow one branch at sums and **both** factors (right first) at
products. A leaf `block` applies just one matrix block (equivalently, restrict input
cell, apply letter, restrict output cell).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Expr

variable {C L : Type}

/-- Simultaneously scaling letters in a homogeneous formula. -/
theorem Homogeneous.eval_scale
    {R k : Type*} [Ring R] [CommSemiring k] [Algebra k R] [Fintype C] [DecidableEq C]
    {w : L → ℕ} {f : Expr C L} {n : ℕ} (h : f.Homogeneous w n)
    (T : L → Matrix C C R) (γ : k) :
    f.eval (fun l => γ ^ w l • T l) = γ ^ n • f.eval T := by
  induction f generalizing n with
  | diag z keep =>
    obtain rfl | rfl := h <;> simp [eval]
  | block i j l =>
    change w l = n at h
    simp [eval, h]
  | add _ _ hf hg =>
    rw [eval, eval, hf h.1, hg h.2, smul_add]
  | mul _ _ hf hg =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := h
    rw [eval, eval, hf h₁, hg h₂, smul_mul_smul_comm, pow_add]

end Expr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma two_k_mul_a : 2 * p.k * p.a = ρ p / 5 := by
  have hq : 0 < (p.q : ℝ) := by exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000008))))) (Nat.add (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))))
    (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008)
    (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000)
    (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat
    (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q_lower p))))) ((by decide +kernel)))
  have hk : 0 < (p.k : ℝ) := by exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat
    (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)
    (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))
    (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000)
    (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000)
    (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)
    (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1)
    (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000)
    (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat
    (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat
    (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 20)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))))) (nat_lit 3) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (Nat.mul (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (nat_lit 4) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat
    (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))))) ((by decide +kernel)))
  unfold Params.a ρ
  field_simp
  ring

lemma cum_slack {i : ℕ} (hi : i ≤ 2 * p.k) :
    0 ≤ i * δ p ∧ i * δ p ≤ ρ p / 100 := by
  have hi' : (i : ℝ) ≤ 2 * p.k := by exact_mod_cast hi
  unfold δ
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg (by linarith only [rates_q846 p]) (by norm_num))
  · have h := mul_le_mul_of_nonneg_right hi' (rates_q846 p).2.2.1.le
    rw [two_k_mul_a] at h
    linarith only [h, (rates_q846 p).1]

namespace Frame

variable {p} (c : Frame p)

lemma ell_eq (P : Plane) : c.ell P = (P 1 - c.Ix.hi * P 0) / c.gap := by
  simp [ell, normal, real_inner_smul_left, inner_sub_left,
    EuclideanSpace.inner_single_left]
  ring

/-! ## Slope geometry -/

lemma strictMono_ratio : StrictMono c.ratio := by
  intro a b hab
  exact (div_lt_div_iff_of_pos_right c.gap_pos).mpr (by linarith)

lemma ell_of_ratio {P : Plane} (h : 0 < P 0) :
    c.ell P = c.ratio (P 1 / P 0) * P 0 := by
  rw [ell_eq, ratio]
  field_simp

lemma ell_anchor {P : Plane} (hy : c.Iy.interior P) :
    P 0 ≤ c.ell P ∧ c.ell P ≤ (1 + ρ p ^ 2) * P 0 := by
  rw [c.ell_of_ratio hy.1]
  constructor
  · apply le_mul_of_one_le_left hy.1.le
    apply (le_div_iff₀ c.gap_pos).mpr
    rw [gap]
    linarith only [hy.2.1]
  · refine mul_le_mul_of_nonneg_right ((div_le_iff₀ c.gap_pos).mpr ?_) hy.1.le
    have h : c.Iy.hi - c.Iy.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.ny
    linarith only [h, hy.2.2, show c.gap = c.Iy.lo - c.Ix.hi from rfl]

lemma ratio_output {t : ℝ} (ht : t ∈ Set.Icc c.Iw.lo c.Iw.hi) :
    c.ratio t ∈ Set.Icc (1 - 2 * ρ p) (1 - ρ p / 2) := by
  unfold ρ
  rw [show 2 * (1 / (p.q : ℝ)) = 2 / p.q by ring,
    show 1 / (p.q : ℝ) / 2 = 1 / (2 * p.q) by ring]
  exact c.triple.fw t ht

lemma ell_output {P : Plane} (hw : c.Iw.interior P) :
    (1 - 2 * ρ p) * P 0 ≤ c.ell P := by
  rw [c.ell_of_ratio hw.1]
  exact mul_le_mul_of_nonneg_right (c.ratio_output ⟨hw.2.1.le, hw.2.2.le⟩).1 hw.1.le

private lemma ratio_lo : 1 - 2 * ρ p ≤ c.ratio c.Iw.lo :=
  (c.ratio_output ⟨le_rfl, c.Iw.sep.le⟩).1

private lemma pos_lo : 0 < c.ratio c.Iw.lo := by
  linarith only [rates_q846 p, c.ratio_lo]

private lemma pos_hi : 0 < c.ratio c.Iw.hi :=
  c.pos_lo.trans (c.strictMono_ratio c.Iw.sep)

lemma interior_output_iff {P : Plane} (h : 0 < P 0) :
    c.Iw.interior P ↔ c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
  rw [openTime, closeTime, inv_mul_lt_iff₀ c.pos_hi, lt_inv_mul_iff₀ c.pos_lo,
    ell_of_ratio _ h, mul_lt_mul_iff_left₀ h, mul_lt_mul_iff_left₀ h,
    c.strictMono_ratio.lt_iff_lt, c.strictMono_ratio.lt_iff_lt]
  exact ((and_iff_right h).trans and_comm)

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Grid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Grid

variable {c : Frame p} (g : Grid c)

lemma card_le : (Fintype.card g.Bin : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) := by
  simpa [Bin] using g.size

lemma time_bounds (i : g.Bin) : L p ≤ g.time i ∧ g.time i ≤ H p := by
  have h : L p ≤ H p := by linarith only [rates_q846 p]
  cases i with
  | mid i =>
    rw [← g.first, ← g.last]
    exact ⟨g.mono (Fin.zero_le _), g.mono (Fin.le_last _)⟩
  | _ => simp [time, h]

lemma span (i j : g.Bin) : g.time i - g.time j ≤ 4 / p.q := by
  have h : H p - L p = 4 / p.q := by unfold H L ρ; ring
  exact (sub_le_sub (g.time_bounds i).2 (g.time_bounds j).1).trans_eq h

lemma mem_ends {i : g.Bin} : i ∈ g.ends ↔ g.IsEnd i := by
  simp [ends]

lemma end_time_ge {i : g.Bin} (h : i ∈ g.ends) : 1 + ρ p / 2 ≤ g.time i := by
  replace h := g.mem_ends.mp h
  cases i with
  | mid i => exact c.output_times_q846.1.trans h.1
  | _ => exact h.elim

/-- Open output sector meets only closed bins assigned to that sector. -/
lemma end_of_cover {i : g.Bin} {P : Plane} (h : P ∈ g.fan.cover i)
    (hw : c.Iw.interior P) : i ∈ g.ends := by
  have he : 0 < c.ell P :=
    (mul_pos (by linarith only [rates_q846 p]) hw.1).trans_le (c.ell_output hw)
  obtain ⟨hlo, hhi⟩ := (c.interior_output_iff hw.1).mp hw
  apply g.mem_ends.mpr
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    have hs : P 0 ≤ L p * c.ell P := by
      rw [← axis_inner, ← g.first]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hs)
    exfalso
    linarith only [hlt, c.output_times_q846, rates_q846 p]
  | high =>
    have hs : H p * c.ell P ≤ P 0 := by
      rw [← axis_inner, ← g.last]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hs.trans_lt hhi)
    exfalso
    linarith only [hlt, c.output_times_q846, rates_q846 p]
  | mid i =>
    have hbounds : g.cut i.castSucc * c.ell P ≤ P 0 ∧ P 0 ≤ g.cut i.succ * c.ell P := by
      rw [← axis_inner]
      exact h.2
    constructor
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hbounds.2)
      obtain ⟨j, hj⟩ := g.has_openTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono (Nat.le_of_lt_succ this)
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hbounds.1.trans_lt hhi)
      obtain ⟨j, hj⟩ := g.has_closeTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono this

/-- Open bins at the end lie inside the open output sector. -/
lemma end_inside {i : g.Bin} {P : Plane} (hi : i ∈ g.ends)
    (h : P ∈ g.fan.inside i) : c.Iw.interior P := by
  replace hi := g.mem_ends.mp hi
  cases i with
  | mid i =>
    have he : 0 < c.ell P := h.1
    have hb : c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
      rw [← axis_inner]
      exact ⟨(mul_le_mul_of_nonneg_right hi.1 he.le).trans_lt h.2.1,
        h.2.2.trans_le (mul_le_mul_of_nonneg_right hi.2 he.le)⟩
    refine (c.interior_output_iff ?_).mpr hb
    exact (mul_pos (by linarith only [c.output_times_q846, rates_q846 p]) he).trans hb.1
  | _ => exact hi.elim

/-- Timestamp test on a closed bin, with the obvious exceptions for tails. -/
lemma stamp {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i) :
    (g.time i = L p ∨ g.time i * c.ell P ≤ P 0) ∧
    (g.time i = H p ∨ P 0 ≤ (g.time i + δ p) * c.ell P) := by
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    refine ⟨.inl rfl, .inr ?_⟩
    rw [← axis_inner]
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ he.le)
    change g.cut 0 ≤ L p + _
    linarith only [g.first, rates_q846 p]
  | high =>
    refine ⟨.inr ?_, .inl rfl⟩
    rw [← axis_inner, time, ← g.last]
    exact h.2
  | mid i =>
    rw [← axis_inner]
    refine ⟨.inr h.2.1, .inr (h.2.2.trans (mul_le_mul_of_nonneg_right ?_ he.le))⟩
    change g.cut i.succ ≤ g.cut i.castSucc + _
    linarith only [g.small i]

lemma lag_of_cover {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i)
    (hl : L p * c.ell P ≤ P 0) (hh : P 0 ≤ H p * c.ell P) :
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ δ p * c.ell P := by
  unfold Frame.lag
  constructor
  · exact sub_nonneg.mpr ((g.stamp he h).1.elim (fun heq ↦ heq.symm ▸ hl) id)
  · rcases (g.stamp he h).2 with heq | hle
    · rw [heq]
      exact (sub_nonpos.mpr hh).trans
        (mul_nonneg (by linarith only [rates_q846 p]) he.le)
    · linarith only [hle]

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Tree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-space decision trees

Sectors, their sides, and a logarithmic-depth binary search tree that sorts
points into bins. Branches may be taken on the boundaries arbitrarily.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n)

lemma normal_ne_zero (j : Fin (n + 1)) : f.normal j ≠ 0 :=
  f.diff_ne _

lemma mem_inside_iff {i : Bin n} {P : Plane} :
    P ∈ f.inside i ↔ ∀ v ∈ f.sides i, 0 < ⟪v, P⟫ := by
  cases i <;>
    simp [inside, sides, normal, inner_sub_left, real_inner_smul_left]

lemma mem_cover_iff {i : Bin n} {P : Plane} :
    P ∈ f.cover i ↔ ∀ v ∈ f.sides i, 0 ≤ ⟪v, P⟫ := by
  cases i <;>
    simp [cover, sides, normal, inner_sub_left, real_inner_smul_left]

lemma inside_subset_cover (i : Bin n) : f.inside i ⊆ f.cover i :=
  fun _ hi => f.mem_cover_iff.mpr fun v hv => (f.mem_inside_iff.mp hi v hv).le

-- In the front half, number the bins from 0 (low) to n+1 (high).
-- Keep an inclusive interval [a,b] and the two endpoint bounds (when
-- present). These suffice even when cuts coincide.
private lemma front_leaf {d a : ℕ} (ha : a ≤ n + 1) (path : Finset Plane)
    (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), a = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  match a with
  | 0 =>
    apply Search.leaf .low
    simpa [sides, Finset.insert_subset_iff, hx] using hi 0 rfl
  | a + 1 =>
    obtain ha | rfl := lt_or_eq_of_le (Nat.le_of_succ_le_succ ha)
    · let i : Fin n := ⟨a, ha⟩
      apply Search.leaf (.mid i)
      simp [sides, Finset.insert_subset_iff, hx, lo i.castSucc rfl, hi i.succ rfl]
    · apply Search.leaf .high
      simp [sides, Finset.insert_subset_iff, hx, lo (Fin.last _) rfl]

private lemma front_search {d a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (size : b < a + 2 ^ d) (path : Finset Plane) (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), b = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  induction d generalizing a b path with
  | zero =>
    have e : a = b := by rw [pow_zero] at size; omega
    subst b
    exact f.front_leaf hb path hx lo hi
  | succ d ih =>
    rcases hab.eq_or_lt with rfl | hab
    · exact f.front_leaf hb path hx lo hi
    let j : Fin (n + 1) := ⟨(a + b) / 2, by omega⟩
    rw [pow_succ] at size
    have : j.val = (a + b) / 2 := rfl
    apply Search.branch (f.normal j) (f.normal_ne_zero j)
    · refine ih (a := j.val + 1) (by omega) hb (by omega) _ (Finset.mem_insert_of_mem hx)
        ?_ (fun l h => Finset.mem_insert_of_mem (hi l h))
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..
    · refine ih (a := a) (b := j.val) (by omega) (by omega) (by omega) _
        (Finset.mem_insert_of_mem hx) (fun l h => Finset.mem_insert_of_mem (lo l h)) ?_
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..

/-- Find a bin by binary cuts: one cut followed by
`d = ceil(log₂(n + 2))` cuts suffice. -/
lemma search (d : ℕ) (hd : n + 2 ≤ 2 ^ d) : f.Search ∅ (d + 1) := by
  apply Search.branch f.x f.x_ne_zero
  · refine f.front_search (Nat.zero_le (n + 1)) le_rfl (by omega) _ (by simp) ?_ ?_ <;>
      intros <;> omega
  · exact .leaf .back (by simp [sides])

lemma unique {P : Plane} {i j : Bin n} (hi : P ∈ f.inside i) (hj : P ∈ f.cover j) :
    i = j := by
  by_cases bi : i = .back
  · subst i
    have hz : ⟪f.x, P⟫ < 0 := hi
    cases j
    · rfl
    all_goals simp only [cover, Set.mem_ofPred_eq] at hj
    all_goals exact (not_lt_of_ge hj.1 hz).elim
  have hz : 0 < ⟪f.x, P⟫ := by
    cases i
    · exact (bi rfl).elim
    all_goals simp only [inside, Set.mem_ofPred_eq] at hi
    all_goals exact hi.1
  have bj : j ≠ .back := by
    rintro rfl
    exact not_lt_of_ge (show ⟪f.x, P⟫ ≤ 0 from hj) hz
  -- Both in front. Compare the relevant endpoints via monotonicity.
  have m {a b : Fin (n + 1)} (h : a ≤ b) :
      f.cut a * ⟪f.x, P⟫ ≤ f.cut b * ⟪f.x, P⟫ :=
    mul_le_mul_of_nonneg_right (f.mono h) hz.le
  cases i
  · contradiction
  all_goals cases j
  all_goals try exact (bj rfl).elim
  all_goals simp only [inside, cover, Set.mem_ofPred_eq] at hi hj
  · rfl
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2.1)).elim
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2)).elim
  · exact (hi.2.1.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (hi.2.2.not_ge ((m (a := i.succ) (b := j.castSucc) h).trans hj.2.1)).elim
    · rw [h]
    · exact (hi.2.1.not_ge (hj.2.2.trans (m (b := i.castSucc) (a := j.succ) h))).elim
  · exact (hi.2.2.not_ge ((m (Fin.le_last _)).trans hj.2)).elim
  · exact (hi.2.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · exact (hi.2.not_ge (hj.2.2.trans (m (Fin.le_last _)))).elim
  · rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Rigid
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of finite geometry to compactified momenta

The rigid approximation filter `P.rigid` on the plane remembers about a momentum `P` not
just each finite tuple of linear coordinates approximately, but all its comparisons with
real numbers (including equalities). In `RigidBase`, finite-dimensionality implies this
filter is nontrivial. Moreover when `P + Q = R` in the closed-relation sense, they admit
joint rigid realizations as well (`SumsTo.realize`).
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open RigidApprox

namespace Stable

variable {p q : Momentum → Prop}

theorem not (h : Stable p) : Stable (fun P ↦ ¬ p P) :=
  fun P ↦ (h P).mono fun _ hx ↦ _root_.not_congr hx

theorem and (hp : Stable p) (hq : Stable q) : Stable (fun P ↦ p P ∧ q P) :=
  fun P ↦ ((hp P).and (hq P)).mono fun _ h ↦ _root_.and_congr h.1 h.2

end Stable

namespace StableObs

variable {f g : Momentum → EReal}

theorem lt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ f P < ↑x) :=
  (h.ge x).not.congr (fun _ ↦ not_le)

theorem gt (h : StableObs f) (x : ℝ) : Stable (fun P ↦ ↑x < f P) :=
  (h.le x).not.congr (fun _ ↦ not_le)

end StableObs

/-- Comparison of an inner product against a real threshold in rigid approximation. -/
theorem eventually_inner_le_iff (P : Momentum) (u : Plane) (b : ℝ) :
    ∀ᶠ x in P.rigid, ⟪u,x⟫ ≤ b ↔ P.coord u ≤ ↑b :=
  ((stableObs_coord u).le b P).mono fun _ h ↦ EReal.coe_le_coe_iff.symm.trans h

/-- Comparison of an inner product against a real threshold in rigid approximation. -/
theorem eventually_inner_ge_iff (P : Momentum) (u : Plane) (b : ℝ) :
    ∀ᶠ x in P.rigid, b ≤ ⟪u,x⟫ ↔ ↑b ≤ P.coord u :=
  ((stableObs_coord u).ge b P).mono fun _ h ↦ EReal.coe_le_coe_iff.symm.trans h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoints for the high digit

Conditions at endpoints use the open sector of the output interval. Endpoints are defined
on all of `Momentum`, avoiding a reduction to finite points in the tag test itself.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace ClockSector

theorem core_of {p : Plane} {I : ClockSector} (h : 0 < p 0) :
    I.core (Momentum.of p) ↔ I.interior p := by
  simp only [core, Momentum.coord, Momentum.of, evalMomentum, EReal.coe_lt_coe_iff]
  simp [interior, PiLp.inner_apply, Fin.sum_univ_two, h, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem endpoint_of {p : Plane} {I : ClockSector} :
    I.Endpoint (Momentum.of p) ↔
      (0.9 ≤ p 0 ∧ p 0 ≤ 1.1) ∧ I.interior p := by
  rw [Endpoint, Momentum.clockHoriz_of_q846]
  exact and_congr_right fun h => core_of (lt_of_lt_of_le (by norm_num) h.1)

end ClockSector

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Motion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Speed geometry: forward and backward invariants

In a transition from `P` to `R = Q + P`, letter momentum `Q` is in the bit sector or
extremely small. In particular, up to the one-step slack `δ`, it can only
* increase the horizontal coordinate,
* decrease `ell`, and
* increase `lag t` for `0 ≤ t ≤ 2`.

This monotonicity lets us bound trajectories both **forward** (from the anchor)
and **backward** (from the endpoint). Intersecting the two invariants pins `ell`
between `0.8` and `2`, and horizontal coordinate divided by `ell` between `L` and
`H`. Now the bins track this time near-exactly, so we can compare time displacement
with horizontal letter momentum locally.

Here we prove the estimates on the plane, for later transfer.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Frame

variable (c : Frame p)

private theorem ec24571_2517_1_15 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec24571_2517_1_33 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec24571_2517_1_25) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec24571_2517_1_25 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec24571_2517_1_25

private theorem ec24571_2517_1_48 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_21 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (And (@LT.lt Real Real.instLT (ec24571_2517_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (@LE.le Real Real.instLE (ec24571_2517_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec24571_2517_1_21 p)

private theorem ec24571_2517_1_51 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (And (@LT.lt Real Real.instLT (ec24571_2517_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p))) (@LE.le Real Real.instLE (ec24571_2517_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec24571_2517_1_21 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec24571_2517_1_48 p).2

private theorem ec24571_2517_1_69 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec24571_2517_1_25) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec24571_2517_1_25 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q_lower p)

private theorem ec24571_2517_1_76 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec24571_2517_1_23)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec24571_2517_1_23)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec24571_2517_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec24571_2517_1_23) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec24571_2517_1_15 p ec24571_2517_1_23 ((by decide +kernel))).2

private theorem ec24571_2517_1_105 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec24571_2517_1_87 (ec24571_2517_1_21 p)) (ec24571_2517_1_21 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24571_2517_1_87 (ec24571_2517_1_21 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec24571_2517_1_106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 ec24571_2517_1_29 ec24571_2517_1_99 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99

private theorem ec24571_2517_1_107 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99

private theorem ec24571_2517_1_108 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99

private theorem ec24571_2517_1_134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24571_2517_1_94 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec24571_2517_1_53 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2517_1_94 p) (ec24571_2517_1_53 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24571_2517_1_32 (ec24571_2517_1_53 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec24571_2517_1_135 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_22 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p)

private theorem ec24571_2517_1_136 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p) ec24571_2517_1_22 (ec24571_2517_1_123 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p)

private theorem ec24571_2517_1_140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_22 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p)

private theorem ec24571_2517_1_160 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LT.lt Real Real.instLT (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LE.le Real Real.instLE (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)

private theorem ec24571_2517_1_164 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_81 p) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2517_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2517_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_81 p) → @LE.le Real Real.instLE (ec24571_2517_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)).2.2.2.2.2

private theorem ec24571_2517_1_174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_90 p) ec24571_2517_1_96) (ec24571_2517_1_90 p) Bool.false (nat_lit 1) (nat_lit 100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec24571_2517_1_90 p) ec24571_2517_1_96 Bool.false (nat_lit 1) (nat_lit 100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec24571_2517_1_83 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec24571_2517_1_190 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (ec24571_2517_1_53 p) (ec24571_2517_1_94 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24571_2517_1_94 p) (ec24571_2517_1_53 p) (ec24571_2517_1_134 p)

private theorem ec24571_2517_1_193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 ec24571_2517_1_3 ec24571_2517_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 ec24571_2517_1_3 ec24571_2517_1_52 ec24571_2517_1_72 ec24571_2517_1_106

private theorem ec24571_2517_1_197 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p)

private theorem ec24571_2517_1_198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_27 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p)

private theorem ec24571_2517_1_201 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p) ec24571_2517_1_27 (ec24571_2517_1_187 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p)

private theorem ec24571_2517_1_202 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_196 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24571_2517_1_196 p)

private theorem ec24571_2517_1_203 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_196 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24571_2517_1_196 p)

private theorem ec24571_2517_1_219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_196 p) ec24571_2517_1_57 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_196 p) ec24571_2517_1_88 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_196 p) (Nat.add ec24571_2517_1_57 ec24571_2517_1_88) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24571_2517_1_196 p) ec24571_2517_1_57 ec24571_2517_1_88

private theorem ec24571_2517_1_236 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p) ec24571_2517_1_8 (ec24571_2517_1_70 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p) ec24571_2517_1_8 (ec24571_2517_1_112 p) (ec24571_2517_1_70 p) (ec24571_2517_1_136 p)

private theorem ec24571_2517_1_273 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p) ec24571_2517_1_6 (ec24571_2517_1_101 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p) ec24571_2517_1_6 (ec24571_2517_1_127 p) (ec24571_2517_1_101 p) (ec24571_2517_1_201 p)

private theorem ec24571_2517_1_274 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_127 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_27 ec24571_2517_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_198 p ec24571_2517_1_6 (ec24571_2517_1_127 p) (ec24571_2517_1_101 p) (ec24571_2517_1_201 p)

private theorem ec24571_2517_1_286 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p)) (ec24571_2517_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_27 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec24571_2517_1_197 p (nat_lit 1) (ec24571_2517_1_94 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec24571_2517_1_273 p)

private theorem ec24571_2517_1_306 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_52 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec24571_2517_1_29 ec24571_2517_1_99 (Nat.add ec24571_2517_1_74 ec24571_2517_1_82) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_52 (nat_lit 0) (ec24571_2517_1_38 ec24571_2517_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec24571_2517_1_110) (ec24571_2517_1_108 ec24571_2517_1_3 ec24571_2517_1_52 ec24571_2517_1_72 ec24571_2517_1_106) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24571_2517_1_110 ec24571_2517_1_74 ec24571_2517_1_82 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24571_2517_1_110 ec24571_2517_1_64 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24571_2517_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_32 (nat_lit 0) ec24571_2517_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec24571_2517_1_110) (ec24571_2517_1_107 (nat_lit 1) ec24571_2517_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec24571_2517_1_193) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24571_2517_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec24571_2517_1_32) ec24571_2517_1_52 ec24571_2517_1_60 ec24571_2517_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24571_2517_1_110 ec24571_2517_1_32 ec24571_2517_1_42 (nat_lit 1000000) (ec24571_2517_1_108 (nat_lit 1) ec24571_2517_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec24571_2517_1_193)) (ec24571_2517_1_107 ec24571_2517_1_3 ec24571_2517_1_52 ec24571_2517_1_72 ec24571_2517_1_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24571_2517_1_52 ec24571_2517_1_32 Bool.false (nat_lit 1000000) (nat_lit 0) ec24571_2517_1_33)))

private theorem ec24571_2517_1_308 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_21 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_52 (ec24571_2517_1_21 p) ec24571_2517_1_306 (ec24571_2517_1_69 p)

private theorem ec24571_2517_1_312 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_94 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_53 p) (ec24571_2517_1_94 p) ((ec24571_2517_1_51 p).1 (ec24571_2517_1_308 p)) (ec24571_2517_1_190 p)

private theorem ec24571_2517_1_315 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_196 p) (Nat.add ec24571_2517_1_50 ec24571_2517_1_73) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2517_1_196 p) (ec24571_2517_1_94 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec24571_2517_1_127 p)) ec24571_2517_1_50 ec24571_2517_1_73 (ec24571_2517_1_198 p (nat_lit 1) (ec24571_2517_1_94 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec24571_2517_1_273 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24571_2517_1_196 p) (ec24571_2517_1_127 p) ec24571_2517_1_56 (nat_lit 100) (ec24571_2517_1_197 p ec24571_2517_1_6 (ec24571_2517_1_127 p) (ec24571_2517_1_101 p) (ec24571_2517_1_201 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2517_1_127 p) (ec24571_2517_1_90 p) Bool.false (nat_lit 1) (nat_lit 99) (ec24571_2517_1_174 p))

private theorem ec24571_2517_1_316 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

private theorem ec24571_2517_1_317 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_128 (ec24571_2517_1_314 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

private theorem ec24571_2517_1_318 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

private theorem ec24571_2517_1_319 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)

private theorem ec24571_2517_1_321 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_323 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_325 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_326 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_327 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24571_2517_1_320 p P)

private theorem ec24571_2517_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_17) ec24571_2517_1_151 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2517_1_17)) (Nat.mul n ec24571_2517_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_329 p P ec24571_2517_1_17 ec24571_2517_1_151

private theorem ec24571_2517_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_17 ec24571_2517_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2517_1_17) (Nat.mul n ec24571_2517_1_150) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_321 p P ec24571_2517_1_17 ec24571_2517_1_150

private theorem ec24571_2517_1_335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_11) ec24571_2517_1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24571_2517_1_11)) (Nat.mul n ec24571_2517_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_329 p P ec24571_2517_1_11 ec24571_2517_1_212

private theorem ec24571_2517_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_112 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec24571_2517_1_22 (ec24571_2517_1_123 p) (Nat.add ec24571_2517_1_75 ec24571_2517_1_86) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_112 p) (nat_lit 0) (ec24571_2517_1_37 ec24571_2517_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24571_2517_1_138 p)) (ec24571_2517_1_140 p ec24571_2517_1_8 (ec24571_2517_1_112 p) (ec24571_2517_1_70 p) (ec24571_2517_1_136 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24571_2517_1_138 p) ec24571_2517_1_75 ec24571_2517_1_86 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24571_2517_1_138 p) ec24571_2517_1_66 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24571_2517_1_138 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_21 p) (nat_lit 0) ec24571_2517_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24571_2517_1_138 p)) (ec24571_2517_1_135 p (nat_lit 1) (ec24571_2517_1_21 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec24571_2517_1_236 p)) (ec24571_2517_1_308 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24571_2517_1_138 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec24571_2517_1_21 p)) (ec24571_2517_1_112 p) ec24571_2517_1_61 ec24571_2517_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24571_2517_1_138 p) (ec24571_2517_1_21 p) ec24571_2517_1_47 (nat_lit 1000) (ec24571_2517_1_140 p (nat_lit 1) (ec24571_2517_1_21 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec24571_2517_1_236 p))) (ec24571_2517_1_135 p ec24571_2517_1_8 (ec24571_2517_1_112 p) (ec24571_2517_1_70 p) (ec24571_2517_1_136 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24571_2517_1_112 p) (ec24571_2517_1_21 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec24571_2517_1_105 p))))

private theorem ec24571_2517_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_124 ec24571_2517_1_11 (ec24571_2517_1_313 p P) (ec24571_2517_1_317 p P)

private theorem ec24571_2517_1_341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_124) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_124 ec24571_2517_1_11 (ec24571_2517_1_313 p P) (ec24571_2517_1_317 p P)

private theorem ec24571_2517_1_342 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_124 (ec24571_2517_1_313 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_124 ec24571_2517_1_11 (ec24571_2517_1_313 p P) (ec24571_2517_1_317 p P)

private theorem ec24571_2517_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_122 (ec24571_2517_1_311 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_122 ec24571_2517_1_18 (ec24571_2517_1_311 p P) (ec24571_2517_1_342 p P)

private theorem ec24571_2517_1_344 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_120 (ec24571_2517_1_310 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_120 ec24571_2517_1_12 (ec24571_2517_1_310 p P) (ec24571_2517_1_343 p P)

private theorem ec24571_2517_1_345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_118 (ec24571_2517_1_307 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_118 ec24571_2517_1_10 (ec24571_2517_1_307 p P) (ec24571_2517_1_344 p P)

private theorem ec24571_2517_1_346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_68 ec24571_2517_1_191 → @Eq Real ec24571_2517_1_68 ec24571_2517_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_207 ec24571_2517_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P ec24571_2517_1_10 ec24571_2517_1_68 ec24571_2517_1_207 ec24571_2517_1_191 (ec24571_2517_1_319 p P ec24571_2517_1_118 ec24571_2517_1_10 (ec24571_2517_1_307 p P) (ec24571_2517_1_344 p P))

private theorem ec24571_2517_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_97 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_117) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_117 (ec24571_2517_1_97 p) (ec24571_2517_1_304 p P) (ec24571_2517_1_345 p P)

private theorem ec24571_2517_1_348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_97 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_117) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_117 (ec24571_2517_1_97 p) (ec24571_2517_1_304 p P) (ec24571_2517_1_345 p P)

private theorem ec24571_2517_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_117 (ec24571_2517_1_304 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_117 (ec24571_2517_1_97 p) (ec24571_2517_1_304 p P) (ec24571_2517_1_345 p P)

private theorem ec24571_2517_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_18) ec24571_2517_1_211 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18)) (Nat.add ec24571_2517_1_205 ec24571_2517_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P (ec24571_2517_1_97 p) ec24571_2517_1_18 ec24571_2517_1_205 ec24571_2517_1_211 (ec24571_2517_1_347 p P)

private theorem ec24571_2517_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_116 (ec24571_2517_1_302 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_116 (ec24571_2517_1_132 p) (ec24571_2517_1_302 p P) (ec24571_2517_1_349 p P)

private theorem ec24571_2517_1_352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_116 (ec24571_2517_1_132 p) (ec24571_2517_1_302 p P) (ec24571_2517_1_349 p P)

private theorem ec24571_2517_1_353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_132 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_116 (ec24571_2517_1_132 p) (ec24571_2517_1_302 p P) (ec24571_2517_1_349 p P)

private theorem ec24571_2517_1_354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_172 p P) ec24571_2517_1_177 → @LT.lt Real Real.instLT (ec24571_2517_1_132 p) (ec24571_2517_1_172 p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_200 ec24571_2517_1_177) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_326 p P (ec24571_2517_1_132 p) (ec24571_2517_1_172 p P) ec24571_2517_1_200 ec24571_2517_1_177 (ec24571_2517_1_353 p P)

private theorem ec24571_2517_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_115 (ec24571_2517_1_114 p) (ec24571_2517_1_300 p P) (ec24571_2517_1_351 p P)

private theorem ec24571_2517_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_114 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_115 (ec24571_2517_1_114 p) (ec24571_2517_1_300 p P) (ec24571_2517_1_351 p P)

private theorem ec24571_2517_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_115 (ec24571_2517_1_300 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_115 (ec24571_2517_1_114 p) (ec24571_2517_1_300 p P) (ec24571_2517_1_351 p P)

private theorem ec24571_2517_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_16 p) ec24571_2517_1_181 → @LE.le Real Real.instLE (ec24571_2517_1_114 p) (ec24571_2517_1_16 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_194 ec24571_2517_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_331 p P (ec24571_2517_1_114 p) (ec24571_2517_1_16 p) ec24571_2517_1_194 ec24571_2517_1_181 (ec24571_2517_1_356 p P)

private theorem ec24571_2517_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_113) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_113 ec24571_2517_1_68 (ec24571_2517_1_298 p P) (ec24571_2517_1_357 p P)

private theorem ec24571_2517_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_113 (ec24571_2517_1_298 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_113 ec24571_2517_1_68 (ec24571_2517_1_298 p P) (ec24571_2517_1_357 p P)

private theorem ec24571_2517_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_113) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_113 ec24571_2517_1_68 (ec24571_2517_1_298 p P) (ec24571_2517_1_357 p P)

private theorem ec24571_2517_1_362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18)) (Nat.add ec24571_2517_1_205 ec24571_2517_1_211) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_350 p P (ec24571_2517_1_319 p P ec24571_2517_1_122 ec24571_2517_1_18 (ec24571_2517_1_311 p P) (ec24571_2517_1_342 p P))

private theorem ec24571_2517_1_363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_45 p) ec24571_2517_1_188 → @LE.le Real Real.instLE ec24571_2517_1_68 (ec24571_2517_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_192 ec24571_2517_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_331 p P ec24571_2517_1_68 (ec24571_2517_1_45 p) ec24571_2517_1_192 ec24571_2517_1_188 (ec24571_2517_1_361 p P)

private theorem ec24571_2517_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_45 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_109 (ec24571_2517_1_45 p) (ec24571_2517_1_297 p P) (ec24571_2517_1_360 p P)

private theorem ec24571_2517_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_45 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_109 (ec24571_2517_1_45 p) (ec24571_2517_1_297 p P) (ec24571_2517_1_360 p P)

private theorem ec24571_2517_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_109 (ec24571_2517_1_297 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_109 (ec24571_2517_1_45 p) (ec24571_2517_1_297 p P) (ec24571_2517_1_360 p P)

private theorem ec24571_2517_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_132 p) ec24571_2517_1_199 → @Eq Real (ec24571_2517_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_260 ec24571_2517_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18) (ec24571_2517_1_132 p) ec24571_2517_1_260 ec24571_2517_1_199 (ec24571_2517_1_362 p P)

private theorem ec24571_2517_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_45 p))) ec24571_2517_1_188 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_323 p P (ec24571_2517_1_45 p) ec24571_2517_1_188 (ec24571_2517_1_364 p P)

private theorem ec24571_2517_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_12) ec24571_2517_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12)) (Nat.add ec24571_2517_1_189 ec24571_2517_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P (ec24571_2517_1_45 p) ec24571_2517_1_12 ec24571_2517_1_189 ec24571_2517_1_209 (ec24571_2517_1_365 p P)

private theorem ec24571_2517_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_103 (ec24571_2517_1_67 p) (ec24571_2517_1_296 p P) (ec24571_2517_1_366 p P)

private theorem ec24571_2517_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_103 (ec24571_2517_1_296 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_103 (ec24571_2517_1_67 p) (ec24571_2517_1_296 p P) (ec24571_2517_1_366 p P)

private theorem ec24571_2517_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_103 (ec24571_2517_1_67 p) (ec24571_2517_1_296 p P) (ec24571_2517_1_366 p P)

private theorem ec24571_2517_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_67 p) ec24571_2517_1_184 → @Eq Real (ec24571_2517_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_188 ec24571_2517_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_45 p)) (ec24571_2517_1_67 p) ec24571_2517_1_188 ec24571_2517_1_184 (ec24571_2517_1_368 p P)

private theorem ec24571_2517_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_97 p) ec24571_2517_1_204 → @Eq Real (ec24571_2517_1_97 p) (ec24571_2517_1_67 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_183 ec24571_2517_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (ec24571_2517_1_67 p) (ec24571_2517_1_97 p) ec24571_2517_1_183 ec24571_2517_1_204 (ec24571_2517_1_370 p P)

private theorem ec24571_2517_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_16 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_102) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_102 (ec24571_2517_1_16 p) (ec24571_2517_1_292 p P) (ec24571_2517_1_371 p P)

private theorem ec24571_2517_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_16 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_102) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_102 (ec24571_2517_1_16 p) (ec24571_2517_1_292 p P) (ec24571_2517_1_371 p P)

private theorem ec24571_2517_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_102 (ec24571_2517_1_292 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_102 (ec24571_2517_1_16 p) (ec24571_2517_1_292 p P) (ec24571_2517_1_371 p P)

private theorem ec24571_2517_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2517_1_16 p)) (Nat.mul (nat_lit 4) ec24571_2517_1_181) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_321 p P (ec24571_2517_1_16 p) ec24571_2517_1_181 (nat_lit 4) (ec24571_2517_1_376 p P)

private theorem ec24571_2517_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec24571_2517_1_16 p))) (Nat.mul (nat_lit 10) ec24571_2517_1_180) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_329 p P (ec24571_2517_1_16 p) ec24571_2517_1_180 (nat_lit 10) (ec24571_2517_1_375 p P)

private theorem ec24571_2517_1_380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_100 (ec24571_2517_1_92 p) (ec24571_2517_1_289 p P) (ec24571_2517_1_377 p P)

private theorem ec24571_2517_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_100 (ec24571_2517_1_92 p) (ec24571_2517_1_289 p P) (ec24571_2517_1_377 p P)

private theorem ec24571_2517_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_100 (ec24571_2517_1_289 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_100 (ec24571_2517_1_92 p) (ec24571_2517_1_289 p P) (ec24571_2517_1_377 p P)

private theorem ec24571_2517_1_383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_95 p) ec24571_2517_1_170 → @Eq Real (ec24571_2517_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec24571_2517_1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_185 ec24571_2517_1_170) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec24571_2517_1_16 p)) (ec24571_2517_1_95 p) ec24571_2517_1_185 ec24571_2517_1_170 (ec24571_2517_1_379 p P)

private theorem ec24571_2517_1_384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2517_1_16 p)) ec24571_2517_1_182 → @Eq Real (ec24571_2517_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2517_1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_179 ec24571_2517_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_328 p P (ec24571_2517_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2517_1_16 p)) ec24571_2517_1_179 ec24571_2517_1_182 (ec24571_2517_1_381 p P)

private theorem ec24571_2517_1_385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_121 P) ec24571_2517_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_92 p) (ec24571_2517_1_121 P)) (Nat.add ec24571_2517_1_178 ec24571_2517_1_173) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_330 p P (ec24571_2517_1_92 p) (ec24571_2517_1_121 P) ec24571_2517_1_178 ec24571_2517_1_173 (ec24571_2517_1_380 p P)

private theorem ec24571_2517_1_386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_172 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_98) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_98 (ec24571_2517_1_172 p P) (ec24571_2517_1_283 p P) (ec24571_2517_1_382 p P)

private theorem ec24571_2517_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_172 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_98) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_98 (ec24571_2517_1_172 p P) (ec24571_2517_1_283 p P) (ec24571_2517_1_382 p P)

private theorem ec24571_2517_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_98 (ec24571_2517_1_283 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_98 (ec24571_2517_1_172 p P) (ec24571_2517_1_283 p P) (ec24571_2517_1_382 p P)

private theorem ec24571_2517_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_91 (ec24571_2517_1_278 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_91 (ec24571_2517_1_121 P) (ec24571_2517_1_278 p P) (ec24571_2517_1_388 p P)

private theorem ec24571_2517_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_121 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_91 (ec24571_2517_1_121 P) (ec24571_2517_1_278 p P) (ec24571_2517_1_388 p P)

private theorem ec24571_2517_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_121 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_91 (ec24571_2517_1_121 P) (ec24571_2517_1_278 p P) (ec24571_2517_1_388 p P)

private theorem ec24571_2517_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_92 p) (ec24571_2517_1_121 P)) ec24571_2517_1_234 → @Eq Real (ec24571_2517_1_172 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_92 p) (ec24571_2517_1_121 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_176 ec24571_2517_1_234) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_328 p P (ec24571_2517_1_172 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_92 p) (ec24571_2517_1_121 P)) ec24571_2517_1_176 ec24571_2517_1_234 (ec24571_2517_1_386 p P)

private theorem ec24571_2517_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12)) (Nat.add ec24571_2517_1_189 ec24571_2517_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_369 p P (ec24571_2517_1_319 p P ec24571_2517_1_120 ec24571_2517_1_12 (ec24571_2517_1_310 p P) (ec24571_2517_1_343 p P))

private theorem ec24571_2517_1_394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_68 ec24571_2517_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_207 ec24571_2517_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_346 p P (ec24571_2517_1_359 p P)

private theorem ec24571_2517_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_207 ec24571_2517_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_394 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec24571_2517_1_52 Bool.false (nat_lit 1000000) (nat_lit 1) ec24571_2517_1_33)

private theorem ec24571_2517_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_84 (ec24571_2517_1_266 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_84 (ec24571_2517_1_95 p) (ec24571_2517_1_266 p P) (ec24571_2517_1_389 p P)

private theorem ec24571_2517_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_84) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_84 (ec24571_2517_1_95 p) (ec24571_2517_1_266 p P) (ec24571_2517_1_389 p P)

private theorem ec24571_2517_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_84) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_84 (ec24571_2517_1_95 p) (ec24571_2517_1_266 p P) (ec24571_2517_1_389 p P)

private theorem ec24571_2517_1_399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_114 p) ec24571_2517_1_195 → @Eq Real (ec24571_2517_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_258 ec24571_2517_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12) (ec24571_2517_1_114 p) ec24571_2517_1_258 ec24571_2517_1_195 (ec24571_2517_1_393 p P)

private theorem ec24571_2517_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 639)) ec24571_2517_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_257 Bool.false (nat_lit 639) (ec24571_2517_1_395 p P)

private theorem ec24571_2517_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_121 P)) ec24571_2517_1_175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_95 p) (ec24571_2517_1_121 P))) (Nat.add ec24571_2517_1_169 ec24571_2517_1_175) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P (ec24571_2517_1_95 p) (ec24571_2517_1_121 P) ec24571_2517_1_169 ec24571_2517_1_175 (ec24571_2517_1_398 p P)

private theorem ec24571_2517_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (ec24571_2517_1_171 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_80) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_80 (ec24571_2517_1_171 p P) ec24571_2517_1_232 (ec24571_2517_1_396 p P)

private theorem ec24571_2517_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_80 ec24571_2517_1_232 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_80 (ec24571_2517_1_171 p P) ec24571_2517_1_232 (ec24571_2517_1_396 p P)

private theorem ec24571_2517_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_171 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_80) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_80 (ec24571_2517_1_171 p P) ec24571_2517_1_232 (ec24571_2517_1_396 p P)

private theorem ec24571_2517_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_79 ec24571_2517_1_218 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_79 ec24571_2517_1_19 ec24571_2517_1_218 (ec24571_2517_1_403 p P)

private theorem ec24571_2517_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_79) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_79 ec24571_2517_1_19 ec24571_2517_1_218 (ec24571_2517_1_403 p P)

private theorem ec24571_2517_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_79) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_79 ec24571_2517_1_19 ec24571_2517_1_218 (ec24571_2517_1_403 p P)

private theorem ec24571_2517_1_408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_54 ec24571_2517_1_144 → @LE.le Real Real.instLE (ec24571_2517_1_171 p P) ec24571_2517_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_165 ec24571_2517_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_331 p P (ec24571_2517_1_171 p P) ec24571_2517_1_54 ec24571_2517_1_165 ec24571_2517_1_144 (ec24571_2517_1_404 p P)

private theorem ec24571_2517_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_77 ec24571_2517_1_186 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_77 ec24571_2517_1_93 ec24571_2517_1_186 (ec24571_2517_1_405 p P)

private theorem ec24571_2517_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_77) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_77 ec24571_2517_1_93 ec24571_2517_1_186 (ec24571_2517_1_405 p P)

private theorem ec24571_2517_1_411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_77) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_77 ec24571_2517_1_93 ec24571_2517_1_186 (ec24571_2517_1_405 p P)

private theorem ec24571_2517_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) ec24571_2517_1_155 → @Eq Real ec24571_2517_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_161 ec24571_2517_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_328 p P ec24571_2517_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) ec24571_2517_1_161 ec24571_2517_1_155 (ec24571_2517_1_406 p P)

private theorem ec24571_2517_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_71 ec24571_2517_1_17 ec24571_2517_1_157 (ec24571_2517_1_409 p P)

private theorem ec24571_2517_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_71 ec24571_2517_1_17 ec24571_2517_1_157 (ec24571_2517_1_409 p P)

private theorem ec24571_2517_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_71 ec24571_2517_1_157 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_71 ec24571_2517_1_17 ec24571_2517_1_157 (ec24571_2517_1_409 p P)

private theorem ec24571_2517_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2517_1_93)) (Nat.mul (nat_lit 594) ec24571_2517_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_329 p P ec24571_2517_1_93 ec24571_2517_1_153 (nat_lit 594) (ec24571_2517_1_410 p P)

private theorem ec24571_2517_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_11 ec24571_2517_1_213 → @Eq Real ec24571_2517_1_11 ec24571_2517_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_153 ec24571_2517_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P ec24571_2517_1_93 ec24571_2517_1_11 ec24571_2517_1_153 ec24571_2517_1_213 (ec24571_2517_1_410 p P)

private theorem ec24571_2517_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_97 p) ec24571_2517_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_260 ec24571_2517_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_367 p P (ec24571_2517_1_352 p P)

private theorem ec24571_2517_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_97 p) (ec24571_2517_1_67 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_183 ec24571_2517_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_374 p P (ec24571_2517_1_348 p P)

private theorem ec24571_2517_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_183 ec24571_2517_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_419 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24571_2517_1_94 p) (ec24571_2517_1_53 p) (ec24571_2517_1_134 p))

private theorem ec24571_2517_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_55 ec24571_2517_1_125 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_55 ec24571_2517_1_20 ec24571_2517_1_125 (ec24571_2517_1_415 p P)

private theorem ec24571_2517_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_55) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_55 ec24571_2517_1_20 ec24571_2517_1_125 (ec24571_2517_1_415 p P)

private theorem ec24571_2517_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_55) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_55 ec24571_2517_1_20 ec24571_2517_1_125 (ec24571_2517_1_415 p P)

private theorem ec24571_2517_1_424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2517_1_17)) (Nat.mul (nat_lit 6) ec24571_2517_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_333 p P (nat_lit 6) (ec24571_2517_1_413 p P)

private theorem ec24571_2517_1_425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) (Nat.mul (nat_lit 2) ec24571_2517_1_150) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_334 p P (nat_lit 2) (ec24571_2517_1_414 p P)

private theorem ec24571_2517_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2517_1_17)) (Nat.mul (nat_lit 3) ec24571_2517_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_333 p P (nat_lit 3) (ec24571_2517_1_413 p P)

private theorem ec24571_2517_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) (Nat.mul (nat_lit 256) ec24571_2517_1_150) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_334 p P (nat_lit 256) (ec24571_2517_1_414 p P)

private theorem ec24571_2517_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) ec24571_2517_1_156 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2517_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_163 ec24571_2517_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_331 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2517_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) ec24571_2517_1_163 ec24571_2517_1_156 (ec24571_2517_1_416 p P)

private theorem ec24571_2517_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_260 ec24571_2517_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_418 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24571_2517_1_127 p) (ec24571_2517_1_90 p) Bool.false (nat_lit 1) (nat_lit 100) (ec24571_2517_1_174 p) ((by decide +kernel))).1 (ec24571_2517_1_312 p))

private theorem ec24571_2517_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_255 Bool.false (nat_lit 127) (ec24571_2517_1_420 p P)

private theorem ec24571_2517_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_43) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_43 ec24571_2517_1_54 ec24571_2517_1_111 (ec24571_2517_1_421 p P)

private theorem ec24571_2517_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_43 ec24571_2517_1_111 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_43 ec24571_2517_1_54 ec24571_2517_1_111 (ec24571_2517_1_421 p P)

private theorem ec24571_2517_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_43) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_43 ec24571_2517_1_54 ec24571_2517_1_111 (ec24571_2517_1_421 p P)

private theorem ec24571_2517_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_20)) ec24571_2517_1_147 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_323 p P ec24571_2517_1_20 ec24571_2517_1_147 (ec24571_2517_1_422 p P)

private theorem ec24571_2517_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_13 ec24571_2517_1_131 → @Eq Real ec24571_2517_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_158 ec24571_2517_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2517_1_17) ec24571_2517_1_13 ec24571_2517_1_158 ec24571_2517_1_131 (ec24571_2517_1_424 p P)

private theorem ec24571_2517_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_14 ec24571_2517_1_143 → @Eq Real ec24571_2517_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_154 ec24571_2517_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2517_1_17) ec24571_2517_1_14 ec24571_2517_1_154 ec24571_2517_1_143 (ec24571_2517_1_426 p P)

private theorem ec24571_2517_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) ec24571_2517_1_252 → @Eq Real ec24571_2517_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_149 ec24571_2517_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_328 p P ec24571_2517_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) ec24571_2517_1_149 ec24571_2517_1_252 (ec24571_2517_1_423 p P)

private theorem ec24571_2517_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_279 Bool.false (nat_lit 127) (ec24571_2517_1_429 p P)

private theorem ec24571_2517_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) (Nat.add ec24571_2517_1_216 ec24571_2517_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_330 p P ec24571_2517_1_31 ec24571_2517_1_19 ec24571_2517_1_216 ec24571_2517_1_162 (ec24571_2517_1_321 p P ec24571_2517_1_11 ec24571_2517_1_213 (nat_lit 2) (ec24571_2517_1_340 p P)) (ec24571_2517_1_407 p P)

private theorem ec24571_2517_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_11 ec24571_2517_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_153 ec24571_2517_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_417 p P (ec24571_2517_1_340 p P)

private theorem ec24571_2517_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_153 ec24571_2517_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_440 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec24571_2517_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_24 ec24571_2517_1_14 ec24571_2517_1_89 (ec24571_2517_1_432 p P)

private theorem ec24571_2517_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_24 ec24571_2517_1_89 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_24 ec24571_2517_1_14 ec24571_2517_1_89 (ec24571_2517_1_432 p P)

private theorem ec24571_2517_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_24 ec24571_2517_1_14 ec24571_2517_1_89 (ec24571_2517_1_432 p P)

private theorem ec24571_2517_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq Real ec24571_2517_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_145 (nat_lit 0)) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_328 p P ec24571_2517_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_145 (nat_lit 0) (ec24571_2517_1_433 p P)

private theorem ec24571_2517_1_446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_18 ec24571_2517_1_210 → @Eq Real ec24571_2517_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_147 ec24571_2517_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_20) ec24571_2517_1_18 ec24571_2517_1_147 ec24571_2517_1_210 (ec24571_2517_1_434 p P)

private theorem ec24571_2517_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec24571_2517_1_68 (ec24571_2517_1_45 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_192 ec24571_2517_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_363 p P (ec24571_2517_1_364 p P)

private theorem ec24571_2517_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_264 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_280 ec24571_2517_1_264) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_280 ec24571_2517_1_264 Bool.false Bool.false (ec24571_2517_1_438 p P)

private theorem ec24571_2517_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) ec24571_2517_1_5 ec24571_2517_1_65 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_316 p P ec24571_2517_1_5 ec24571_2517_1_32 ec24571_2517_1_65 (ec24571_2517_1_443 p P)

private theorem ec24571_2517_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 ec24571_2517_1_5) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P ec24571_2517_1_5 ec24571_2517_1_32 ec24571_2517_1_65 (ec24571_2517_1_443 p P)

private theorem ec24571_2517_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 ec24571_2517_1_5) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P ec24571_2517_1_5 ec24571_2517_1_32 ec24571_2517_1_65 (ec24571_2517_1_443 p P)

private theorem ec24571_2517_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_54 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_145 (nat_lit 0)) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_445 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24571_2517_1_320 p P))

private theorem ec24571_2517_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_145 (nat_lit 0)) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_452 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

private theorem ec24571_2517_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 5887)) ec24571_2517_1_245) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_245 Bool.false (nat_lit 5887) (ec24571_2517_1_441 p P)

private theorem ec24571_2517_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_192 ec24571_2517_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_447 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec24571_2517_1_52 (ec24571_2517_1_21 p) (ec24571_2517_1_69 p) ec24571_2517_1_306)

private theorem ec24571_2517_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec24571_2517_1_114 p) (ec24571_2517_1_16 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_194 ec24571_2517_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_358 p P (ec24571_2517_1_376 p P)

private theorem ec24571_2517_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) ec24571_2517_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24571_2517_1_128 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_318 p P (nat_lit 1) ec24571_2517_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236784)) (ec24571_2517_1_449 p P)

private theorem ec24571_2517_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24571_2517_1_128 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_319 p P (nat_lit 1) ec24571_2517_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 236784)) (ec24571_2517_1_449 p P)

private theorem ec24571_2517_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_148 Bool.false (nat_lit 127) (ec24571_2517_1_453 p P)

private theorem ec24571_2517_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_93 ec24571_2517_1_159 → @Eq Real ec24571_2517_1_93 ec24571_2517_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_137 ec24571_2517_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P ec24571_2517_1_32 ec24571_2517_1_93 ec24571_2517_1_137 ec24571_2517_1_159 (ec24571_2517_1_450 p P)

private theorem ec24571_2517_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 639)) ec24571_2517_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_251 Bool.false (nat_lit 639) (ec24571_2517_1_455 p P)

private theorem ec24571_2517_1_462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_268 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_250 ec24571_2517_1_268) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_250 ec24571_2517_1_268 Bool.false Bool.false (ec24571_2517_1_454 p P)

private theorem ec24571_2517_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add (nat_lit 0) ec24571_2517_1_139) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_326 p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24571_2517_1_32 (nat_lit 0) ec24571_2517_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24571_2517_1_320 p P)) (ec24571_2517_1_451 p P)

private theorem ec24571_2517_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add (nat_lit 0) ec24571_2517_1_139) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_463 p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec24571_2517_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec24571_2517_1_132 p) (ec24571_2517_1_172 p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_200 ec24571_2517_1_177) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_354 p P (ec24571_2517_1_387 p P)

private theorem ec24571_2517_1_466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_254 ec24571_2517_1_290) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_254 ec24571_2517_1_290 Bool.false Bool.false (ec24571_2517_1_461 p P)

private theorem ec24571_2517_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_194 ec24571_2517_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_456 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec24571_2517_1_112 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M_lower p) (ec24571_2517_1_338 p))

private theorem ec24571_2517_1_468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 19549)) ec24571_2517_1_142) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_142 Bool.true (nat_lit 19549) (ec24571_2517_1_464 p P)

private theorem ec24571_2517_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24571_2517_1_45 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_188 ec24571_2517_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_373 p P (ec24571_2517_1_372 p P)

private theorem ec24571_2517_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_188 ec24571_2517_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_469 p P (ec24571_2517_1_48 p).1

private theorem ec24571_2517_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24571_2517_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_147 ec24571_2517_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_446 p P (ec24571_2517_1_318 p P ec24571_2517_1_122 ec24571_2517_1_18 (ec24571_2517_1_311 p P) (ec24571_2517_1_342 p P))

private theorem ec24571_2517_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_147 ec24571_2517_1_210) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_471 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 100))

private theorem ec24571_2517_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 767)) ec24571_2517_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_247 Bool.false (nat_lit 767) (ec24571_2517_1_467 p P)

private theorem ec24571_2517_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_30 ec24571_2517_1_14)) (Nat.add ec24571_2517_1_215 ec24571_2517_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P ec24571_2517_1_30 ec24571_2517_1_14 ec24571_2517_1_215 ec24571_2517_1_141 (ec24571_2517_1_335 p P (nat_lit 3) (ec24571_2517_1_341 p P)) (ec24571_2517_1_444 p P)

private theorem ec24571_2517_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_146 ec24571_2517_1_152) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_146 ec24571_2517_1_152 Bool.true Bool.false (ec24571_2517_1_468 p P)

private theorem ec24571_2517_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_246) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_246 Bool.false (nat_lit 127) (ec24571_2517_1_470 p P)

private theorem ec24571_2517_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_240) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_240 Bool.false (nat_lit 127) (ec24571_2517_1_472 p P)

private theorem ec24571_2517_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_12 ec24571_2517_1_208 → @Eq Real ec24571_2517_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_30 ec24571_2517_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_239 ec24571_2517_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_30 ec24571_2517_1_14) ec24571_2517_1_12 ec24571_2517_1_239 ec24571_2517_1_208 (ec24571_2517_1_474 p P)

private theorem ec24571_2517_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_276 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_253 ec24571_2517_1_276) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_253 ec24571_2517_1_276 Bool.false Bool.false (ec24571_2517_1_473 p P)

private theorem ec24571_2517_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_114 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_45 p) ec24571_2517_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_258 ec24571_2517_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_399 p P (ec24571_2517_1_355 p P)

private theorem ec24571_2517_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_248 ec24571_2517_1_259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_248 ec24571_2517_1_259 Bool.false Bool.false (ec24571_2517_1_476 p P)

private theorem ec24571_2517_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_36 ec24571_2517_1_13)) (Nat.add ec24571_2517_1_214 ec24571_2517_1_133) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_325 p P ec24571_2517_1_36 ec24571_2517_1_13 ec24571_2517_1_214 ec24571_2517_1_133 (ec24571_2517_1_335 p P (nat_lit 6) (ec24571_2517_1_341 p P)) (ec24571_2517_1_458 p P)

private theorem ec24571_2517_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_258 ec24571_2517_1_195) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_480 p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24571_2517_1_112 p) (ec24571_2517_1_21 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec24571_2517_1_105 p) ((by decide +kernel))).1 (ec24571_2517_1_308 p))

private theorem ec24571_2517_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) ec24571_2517_1_10 ec24571_2517_1_206 → @Eq Real ec24571_2517_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_36 ec24571_2517_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_237 ec24571_2517_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_36 ec24571_2517_1_13) ec24571_2517_1_10 ec24571_2517_1_237 ec24571_2517_1_206 (ec24571_2517_1_482 p P)

private theorem ec24571_2517_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 767)) ec24571_2517_1_275) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_275 Bool.false (nat_lit 767) (ec24571_2517_1_483 p P)

private theorem ec24571_2517_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_92 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24571_2517_1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_179 ec24571_2517_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_384 p P (ec24571_2517_1_378 p P)

private theorem ec24571_2517_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_179 ec24571_2517_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_486 p P (ec24571_2517_1_15 p ec24571_2517_1_26 ((by decide +kernel))).2.2.1

private theorem ec24571_2517_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_241) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_241 Bool.false (nat_lit 127) (ec24571_2517_1_487 p P)

private theorem ec24571_2517_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_242 ec24571_2517_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_242 ec24571_2517_1_285 Bool.false Bool.false (ec24571_2517_1_488 p P)

private theorem ec24571_2517_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_30 ec24571_2517_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_239 ec24571_2517_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_478 p P (ec24571_2517_1_318 p P ec24571_2517_1_120 ec24571_2517_1_12 (ec24571_2517_1_310 p P) (ec24571_2517_1_343 p P))

private theorem ec24571_2517_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_239 ec24571_2517_1_208) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_490 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2517_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_92 p) (ec24571_2517_1_121 P)) (Nat.add ec24571_2517_1_178 ec24571_2517_1_173) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_385 p P (ec24571_2517_1_390 p P)

private theorem ec24571_2517_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_95 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec24571_2517_1_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_185 ec24571_2517_1_170) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_383 p P (ec24571_2517_1_397 p P)

private theorem ec24571_2517_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_185 ec24571_2517_1_170) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_493 p P (ec24571_2517_1_76 p).2.1

private theorem ec24571_2517_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 767)) ec24571_2517_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_271 Bool.false (nat_lit 767) (ec24571_2517_1_491 p P)

private theorem ec24571_2517_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_235) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_235 Bool.false (nat_lit 127) (ec24571_2517_1_494 p P)

private theorem ec24571_2517_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_243 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_272 ec24571_2517_1_243) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_272 ec24571_2517_1_243 Bool.false Bool.false (ec24571_2517_1_495 p P)

private theorem ec24571_2517_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_238 ec24571_2517_1_256) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_238 ec24571_2517_1_256 Bool.false Bool.false (ec24571_2517_1_496 p P)

private theorem ec24571_2517_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_36 ec24571_2517_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_237 ec24571_2517_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_484 p P (ec24571_2517_1_318 p P ec24571_2517_1_118 ec24571_2517_1_10 (ec24571_2517_1_307 p P) (ec24571_2517_1_344 p P))

private theorem ec24571_2517_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_237 ec24571_2517_1_206) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_499 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2517_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_95 p) (ec24571_2517_1_121 P))) (Nat.add ec24571_2517_1_169 ec24571_2517_1_175) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_401 p P (ec24571_2517_1_391 p P)

private theorem ec24571_2517_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 639)) ec24571_2517_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_269 Bool.false (nat_lit 639) (ec24571_2517_1_500 p P)

private theorem ec24571_2517_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24571_2517_1_320 p P) (ec24571_2517_1_171 p P) ec24571_2517_1_166 → @Eq Real (ec24571_2517_1_171 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_95 p) (ec24571_2517_1_121 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_233 ec24571_2517_1_166) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_327 p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_95 p) (ec24571_2517_1_121 P)) (ec24571_2517_1_171 p P) ec24571_2517_1_233 ec24571_2517_1_166 (ec24571_2517_1_501 p P)

private theorem ec24571_2517_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_288 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_270 ec24571_2517_1_288) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_270 ec24571_2517_1_288 Bool.false Bool.false (ec24571_2517_1_502 p P)

private theorem ec24571_2517_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec24571_2517_1_171 p P) ec24571_2517_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_165 ec24571_2517_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_408 p P (ec24571_2517_1_431 p P)

private theorem ec24571_2517_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_161 ec24571_2517_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_412 p P (ec24571_2517_1_425 p P)

private theorem ec24571_2517_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_161 ec24571_2517_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_506 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2517_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_229 Bool.false (nat_lit 127) (ec24571_2517_1_507 p P)

private theorem ec24571_2517_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24571_2517_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_163 ec24571_2517_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_428 p P (ec24571_2517_1_427 p P)

private theorem ec24571_2517_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_163 ec24571_2517_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_509 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec24571_2517_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 22)) ec24571_2517_1_228) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_228 Bool.false (nat_lit 22) (ec24571_2517_1_510 p P)

private theorem ec24571_2517_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_93 ec24571_2517_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_137 ec24571_2517_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_460 p P (ec24571_2517_1_411 p P)

private theorem ec24571_2517_1_513 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_137 ec24571_2517_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_512 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec24571_2517_1_93 ec24571_2517_1_32 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec24571_2517_1_514 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_230 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_231 ec24571_2517_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_231 ec24571_2517_1_230 Bool.false Bool.false (ec24571_2517_1_511 p P)

private theorem ec24571_2517_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_154 ec24571_2517_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_436 p P (ec24571_2517_1_442 p P)

private theorem ec24571_2517_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24571_2517_1_31 ec24571_2517_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_149 ec24571_2517_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_437 p P (ec24571_2517_1_439 p P)

private theorem ec24571_2517_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_154 ec24571_2517_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_515 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2517_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_149 ec24571_2517_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_516 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec24571_2517_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 19549)) ec24571_2517_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_220 Bool.false (nat_lit 19549) (ec24571_2517_1_513 p P)

private theorem ec24571_2517_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 767)) ec24571_2517_1_222) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_222 Bool.false (nat_lit 767) (ec24571_2517_1_517 p P)

private theorem ec24571_2517_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 127)) ec24571_2517_1_265) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_265 Bool.false (nat_lit 127) (ec24571_2517_1_518 p P)

private theorem ec24571_2517_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_248 ec24571_2517_1_259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_481 p P (ec24571_2517_1_400 p P)

private theorem ec24571_2517_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_223 ec24571_2517_1_282) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_223 ec24571_2517_1_282 Bool.false Bool.false (ec24571_2517_1_519 p P)

private theorem ec24571_2517_1_524 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec24571_2517_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec24571_2517_1_17) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_158 ec24571_2517_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_435 p P (ec24571_2517_1_457 p P)

private theorem ec24571_2517_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_158 ec24571_2517_1_131) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_524 p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))

private theorem ec24571_2517_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_277 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_267 ec24571_2517_1_277) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_267 ec24571_2517_1_277 Bool.false Bool.false (ec24571_2517_1_521 p P)

private theorem ec24571_2517_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ (nat_lit 639)) ec24571_2517_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P ec24571_2517_1_217 Bool.false (nat_lit 639) (ec24571_2517_1_525 p P)

private theorem ec24571_2517_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_221 ec24571_2517_1_225) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_221 ec24571_2517_1_225 Bool.false Bool.false (ec24571_2517_1_527 p P)

private theorem ec24571_2517_1_529 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_172 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_92 p) (ec24571_2517_1_121 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_176 ec24571_2517_1_234) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_392 p P (ec24571_2517_1_492 p P)

private theorem ec24571_2517_1_530 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_146 ec24571_2517_1_152) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_475 p P (ec24571_2517_1_459 p P)

private theorem ec24571_2517_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec24571_2517_1_171 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24571_2517_1_95 p) (ec24571_2517_1_121 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_233 ec24571_2517_1_166) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_503 p P (ec24571_2517_1_402 p P)

private theorem ec24571_2517_1_532 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_238 ec24571_2517_1_256) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_498 p P (ec24571_2517_1_430 p P)

private theorem ec24571_2517_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_253 ec24571_2517_1_276) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_479 p P (ec24571_2517_1_485 p P)

private theorem ec24571_2517_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_272 ec24571_2517_1_243) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_497 p P (ec24571_2517_1_477 p P)

private theorem ec24571_2517_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_242 ec24571_2517_1_285) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_489 p P (ec24571_2517_1_522 p P)

private theorem ec24571_2517_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_301 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_295 ec24571_2517_1_301) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_295 ec24571_2517_1_301 Bool.false Bool.false (ec24571_2517_1_535 p P)

private theorem ec24571_2517_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_254 ec24571_2517_1_290) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_466 p P (ec24571_2517_1_533 p P)

private theorem ec24571_2517_1_538 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_299 ec24571_2517_1_305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_299 ec24571_2517_1_305 Bool.false Bool.false (ec24571_2517_1_537 p P)

private theorem ec24571_2517_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_231 ec24571_2517_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_514 p P (ec24571_2517_1_508 p P)

private theorem ec24571_2517_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_221 ec24571_2517_1_225) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_528 p P (ec24571_2517_1_520 p P)

private theorem ec24571_2517_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_270 ec24571_2517_1_288) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_504 p P (ec24571_2517_1_534 p P)

private theorem ec24571_2517_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_223 ec24571_2517_1_282) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_523 p P (ec24571_2517_1_532 p P)

private theorem ec24571_2517_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_250 ec24571_2517_1_268) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_462 p P (ec24571_2517_1_540 p P)

private theorem ec24571_2517_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_287 ec24571_2517_1_293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_287 ec24571_2517_1_293 Bool.false Bool.false (ec24571_2517_1_543 p P)

private theorem ec24571_2517_1_545 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_267 ec24571_2517_1_277) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_526 p P (ec24571_2517_1_539 p P)

private theorem ec24571_2517_1_546 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_295 ec24571_2517_1_301) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_536 p P (ec24571_2517_1_541 p P)

private theorem ec24571_2517_1_547 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_287 ec24571_2517_1_293) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_544 p P (ec24571_2517_1_545 p P)

private theorem ec24571_2517_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) ec24571_2517_1_336 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add ec24571_2517_1_309 ec24571_2517_1_336) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P ec24571_2517_1_309 ec24571_2517_1_336 Bool.false Bool.false (ec24571_2517_1_547 p P)

private theorem ec24571_2517_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LT.lt Real Real.instLT (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_85 p) → @LE.le Real Real.instLE (ec24571_2517_1_85 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_160 p P

private theorem ec24571_2517_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_322 p P

private theorem ec24571_2517_1_552 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_81 p) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2517_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec24571_2517_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_81 p) → @LE.le Real Real.instLE (ec24571_2517_1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec24571_2517_1_119 P) → @LE.le Real Real.instLE (ec24571_2517_1_119 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_81 p) (ec24571_2517_1_119 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_81 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24571_2517_1_119 P))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_164 p P

private theorem ec24571_2517_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24571_2517_1_320 p P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec24571_2517_1_324 p P

private theorem ec24571_2517_1_554 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p)) → @LT.lt Real Real.instLT (ec24571_2517_1_126 p) (ec24571_2517_1_551 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec24571_2517_1_551 p P) (ec24571_2517_1_126 p) h

private theorem ec24571_2517_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_551 p P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_127 p) (ec24571_2517_1_551 p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p) ec24571_2517_1_104 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_127 p) (nat_lit 0) ec24571_2517_1_58 (ec24571_2517_1_202 p) (ec24571_2517_1_274 p) (nat_lit 99) ((by decide +kernel)) Bool.false (ec24571_2517_1_219 p Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24571_2517_1_196 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_94 p) (nat_lit 0) ec24571_2517_1_44 (ec24571_2517_1_203 p) (ec24571_2517_1_286 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_53 p) (ec24571_2517_1_94 p) ((ec24571_2517_1_51 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1) (ec24571_2517_1_190 p))) (ec24571_2517_1_315 p))) (ec24571_2517_1_554 p P h)

private theorem ec24571_2517_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec24571_2517_1_85 p) (ec24571_2517_1_119 P)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p))) ↦ (ec24571_2517_1_549 p P).1 ((ec24571_2517_1_76 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_112 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec24571_2517_1_338 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M_lower p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24571_2517_1_119 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24571_2517_1_119 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24571_2517_1_551 p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec24571_2517_1_552 p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec24571_2517_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) (ec24571_2517_1_555 p P h)))

private theorem ec24571_2517_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) → Not (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@Norm.norm OAI.NumberTheory.Transcendence.Tensor.Plane (@PiLp.instNorm (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (fun (x : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real) (Fin.fintype (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) fun (i : Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) ↦ Real.norm) P)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (h_1 : Not (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 236784) ec24571_2517_1_128 (ec24571_2517_1_314 p P) (Nat.add ec24571_2517_1_337 ec24571_2517_1_339) (ec24571_2517_1_550 p P ec24571_2517_1_337 ec24571_2517_1_339 Bool.true Bool.false (ec24571_2517_1_550 p P ec24571_2517_1_303 ec24571_2517_1_332 Bool.true Bool.false (ec24571_2517_1_550 p P ec24571_2517_1_281 ec24571_2517_1_291 Bool.true Bool.false (ec24571_2517_1_550 p P ec24571_2517_1_249 ec24571_2517_1_224 Bool.true Bool.true (ec24571_2517_1_553 p P ec24571_2517_1_244 Bool.true (nat_lit 127) (ec24571_2517_1_465 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec24571_2517_1_127 p) (ec24571_2517_1_551 p P) (ec24571_2517_1_554 p P h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec24571_2517_1_27 (ec24571_2517_1_187 p) ec24571_2517_1_104 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_127 p) (nat_lit 0) ec24571_2517_1_58 (ec24571_2517_1_202 p) (ec24571_2517_1_274 p) (nat_lit 99) ((by decide +kernel)) (ec24571_2517_1_219 p Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24571_2517_1_196 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24571_2517_1_94 p) (nat_lit 0) ec24571_2517_1_44 (ec24571_2517_1_203 p) (ec24571_2517_1_286 p) (ec24571_2517_1_312 p)) (ec24571_2517_1_315 p)))))) (ec24571_2517_1_530 p P)) (ec24571_2517_1_542 p P)) (ec24571_2517_1_546 p P)) (ec24571_2517_1_548 p P (ec24571_2517_1_538 p P (ec24571_2517_1_550 p P ec24571_2517_1_294 ec24571_2517_1_284 Bool.false Bool.false (ec24571_2517_1_448 p P (ec24571_2517_1_553 p P ec24571_2517_1_263 Bool.false (nat_lit 127) (ec24571_2517_1_529 p P ((ec24571_2517_1_552 p P).2.2.2.2.2.1 (ec24571_2517_1_555 p P h_1))))) (ec24571_2517_1_550 p P ec24571_2517_1_227 ec24571_2517_1_262 Bool.false Bool.false (ec24571_2517_1_553 p P ec24571_2517_1_226 Bool.false (nat_lit 127) (ec24571_2517_1_505 p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec24571_2517_1_167 p P) ec24571_2517_1_32 h (ec24571_2517_1_556 p P h_1)))) (ec24571_2517_1_553 p P ec24571_2517_1_261 Bool.false (nat_lit 127) (ec24571_2517_1_531 p P ((ec24571_2517_1_549 p P).2.2.2.2.2.2.2.2.2.2.1 (ec24571_2517_1_556 p P h_1))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma tiny_anchor {P : Plane} (h : p.M ^ 10 * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ ρ p / 100 := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec24571_2517_1_168 p P) (ec24571_2517_1_126 p)) (ec24571_2517_1_557 p P h))

lemma anchor_forward {P : Plane} (hy : c.Anchor P) : c.Forward 0 P := by
  have hr := (rates_q846 p).1
  have hl : 0 < L' p ∧ L' p ≤ 1 := by
    unfold L'
    constructor <;> linarith only [rates_q846 p]
  simp only [Forward, Nat.cast_zero, zero_mul, sub_zero]
  rcases hy with hy | hy
  · -- Here ell ≤ (1 + ρ²) s. Use (L') (1 + ρ²) ≤ 1.
    have hl' : L' p * (1 + ρ p ^ 2) ≤ 1 := by
      unfold L'
      have := mul_le_mul_of_nonneg_left (rates_q846 p).2.1 hr.le
      linarith only [this, pow_nonneg hr.le 3, hr]
    unfold lag
    have := mul_le_mul_of_nonneg_left (c.ell_anchor hy).2 hl.1.le
    linarith only [this, mul_le_mul_of_nonneg_right hl' hy.1.le, hr]
  · exact neg_le_of_abs_le ((c.tiny_q846 (tiny_anchor hy)).2.2 _ (by rw [abs_of_pos hl.1]; linarith))

lemma anchor_interior {P : Plane} (hy : c.Anchor P) (ht : c.Target 0 P) :
    c.Iy.interior P := by
  rcases hy with hy | hy
  · exact hy
  · have he := le_of_abs_le (c.tiny_q846 (tiny_anchor hy)).2.1
    have hlow : 0.8 ≤ c.ell P := by simpa using ht.1
    linarith only [hlow, he, rates_q846 p]

lemma endpoint_target {P : Plane} (hs : P 0 ∈ Set.Icc 0.9 1.1) (hw : c.Iw.interior P) :
    c.Target (2 * p.k) P := by
  have he : 0.85 ≤ c.ell P := by
    apply le_trans _ (c.ell_output hw)
    refine le_trans (b := (0.99 : ℝ) * 0.9) (by norm_num) ?_
    exact mul_le_mul (by linarith only [rates_q846 p]) hs.1 (by norm_num) (by linarith only [rates_q846 p])
  have herr := (cum_slack p le_rfl).2
  refine ⟨by linarith only [he, herr, rates_q846 p], by linarith only [hs.2, herr, rates_q846 p], ?_⟩
  have hm := ((c.interior_output_iff hw.1).mp hw).2
  have hgap : ρ p / 2 ≤ H p - c.closeTime := by linarith only [c.output_times_q846, rates_q846 p]
  have hr := (rates_q846 p).1
  have h := mul_le_mul hgap he (by norm_num) (by linarith only [hgap, hr])
  unfold lag
  linarith only [hm, h, hr, herr]

/-- The two invariants together ensure `ell` remains in a bounded interval
away from zero, and the angular time `s / ell` remains in the time window. -/
lemma pin {P : Plane} {n : ℕ} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
      L p * c.ell P ≤ P 0 ∧ P 0 ≤ H p * c.ell P := by
  obtain ⟨he, hs, hlag⟩ := ht
  have herr := cum_slack p hn
  have he' : 0.8 ≤ c.ell P := by linarith only [he, herr.1]
  have hl : L p * c.ell P ≤ P 0 := by
    have hr := (rates_q846 p).1
    unfold L
    unfold Forward lag L' at hf
    linarith only [mul_le_mul_of_nonneg_left he' hr.le, hf, herr.2, hr]
  have he'' : 0.99 * c.ell P ≤ P 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [rates_q846 p]) (by linarith only [he'])) hl
  unfold lag at hlag
  exact ⟨⟨he', by linarith only [he'', hs, herr.1]⟩, hl, by linarith only [hlag, herr.1]⟩

end Frame

namespace Grid

variable {c : Frame p} (g : Grid c)

lemma anchor_time {P : Plane} {i : g.Bin}
    (hy : c.Anchor P) (ht : c.Target 0 P) (hi : P ∈ g.fan.cover i) :
    g.time i ≤ 1 := by
  obtain ⟨⟨he, -⟩, hl, hh⟩ := c.pin (by omega) (c.anchor_forward hy) ht
  have he' : 0 < c.ell P := by linarith only [he]
  have hlag := (g.lag_of_cover he' hi hl hh).1
  apply (mul_le_mul_iff_left₀ he').mp
  rw [one_mul]
  exact (sub_nonneg.mp hlag).trans (c.ell_anchor (c.anchor_interior hy ht)).1

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Transfer
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.sumsTo_zero_right _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer speed geometry to compactified momentum space

Both forward and target bounds are decided in rigid approximation, as they're
given by finitely many linear inequalities. This lets us transfer the local
propagation estimates for a transition `R = Q + P` to the closed addition relation.
-/

section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Grid

variable {c : Frame p} (g : Grid c)

variable {g} {s : Tag.Scene g.Bin}

private lemma endpoint_bin (h : g.Fits s) {P : Momentum} {i : g.Bin}
    (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ g.ends := by
  obtain ⟨x, ⟨-, hx⟩, hx'⟩ := ((h.endpoint he).and (h.cone hi)).exists
  exact g.end_of_cover hx' hx

private lemma slack_mono (p : Params) {n m : ℕ} (h : n ≤ m) : n * δ p ≤ m * δ p :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith only [rates_q846 p])

theorem speed_scene (h : g.Fits s) :
    Nonempty (Tag.Speed p s) := by
  exact ⟨{
    forward n := {P | ∀ᶠ x in P.rigid, c.Forward n x}
    target n := {P | ∀ᶠ x in P.rigid, c.Target n x}
    forward_mono := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Forward at hx ⊢
      linarith only [slack_mono p hnm, hx]
    target_anti := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Target at hx ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [slack_mono p hnm, hx]
    anchor_forward := fun _ hp ↦ (h.anchor hp).mono fun _ ↦ c.anchor_forward
    endpoint_target := fun _ hp ↦ (h.endpoint hp).mono fun _ hx ↦ c.endpoint_target hx.1 hx.2
    step := fun _ ha hq ↦ c.step_rigid_q846 ha (h.letter hq)
    speed := by
      intro n i j P Q R hn ha hq hp hr hj hi
      have hlow := Q.eventually_inner_le_iff (EuclideanSpace.single 0 1) (p.a / 4)
      have hhigh := Q.eventually_inner_ge_iff (EuclideanSpace.single 0 1) (4 * p.b)
      simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
        at hlow hhigh
      obtain ⟨y, x, ⟨hy, hyl, hyh⟩, ⟨hx, hx'⟩, hz, hz'⟩ := ha.realize
        ((h.letter hq).and (hlow.and hhigh))
        (Eventually.and hp (h.cone hj))
        (Eventually.and hr (h.cone hi))
      have hs := g.speed_q846 hn hy hx hz hx' hz'
      rw [h.time]
      exact ⟨fun hl ↦ hs.1 (hyl.mpr hl), fun hh ↦ hs.2 (hyh.mpr hh)⟩
    gap := by
      intro i j P R hp ht hr hj hi
      obtain ⟨x, hx, hxt, hx'⟩ := ((h.anchor hp).and (Eventually.and ht (h.cone hj))).exists
      rw [h.time, two_k_mul_a]
      linarith only [(rates_q846 p).1, g.anchor_time hx hxt hx', g.end_time_ge (endpoint_bin h hr hi)]
    unique := by
      intro i j P ht hi hj
      obtain ⟨x, hxt, hxi, hxj⟩ := (Eventually.and ht ((h.safe hi).and (h.cone hj))).exists
      rcases hxi with hxi | he
      · exact g.fan.unique hxi hxj
      · have hl : 0.8 ≤ c.ell x := by simpa using hxt.1
        linarith only [rates_q846 p, hl, le_of_abs_le (c.tiny_q846 (Frame.tiny_letter_q846 he)).2.1]
    mem_ends := by rw [h.ends]; exact fun he hi ↦ endpoint_bin h he hi
    not_safe := by
      rw [h.ends]
      intro i P hr hi hp
      obtain ⟨x, ⟨hs, hw⟩, hxi⟩ := ((h.rest hr).and (h.safe hp)).exists
      rcases hxi with hxi | he
      · exact hw (g.end_inside hi hxi)
      · linarith only [rates_q846 p, hs.1, le_of_abs_le (c.tiny_q846 (Frame.tiny_letter_q846 he)).1]
  }⟩

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_EndpointStable
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rigidity of endpoint tests
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Momentum

theorem ClockSector.stable_core (I : ClockSector) : Stable I.core :=
  ((stableObs_coord _).gt _).and ((stableObs_coord _).lt _)

theorem ClockSector.stable_endpoint (I : ClockSector) : Stable I.Endpoint :=
  stable_clockHoriz_q846.and I.stable_core

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Theorem
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.sumsTo_zero_right _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.not_pass _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.pass_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralAlgebra.spec_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock geometry theorem

For any clock pitch (the input geometry of one job), we provide a timed fan,
end bins, Peel profile, and speed control for tag propagation.
-/

section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch

open Fan (Bin)
open Geometry

variable {p : Params}

private theorem or_tiny {D : ℝ} {U : Cell} {region : Plane → Prop} {P : Momentum}
    (wall : ∀ x, ¬ region x → D * ‖x‖ ≤ U.support x)
    (h : ∀ᶠ x in P.rigid, U.support x ≤ 3 / 4) :
    ∀ᶠ x in P.rigid, region x ∨ D * ‖x‖ ≤ 1 :=
  h.mono fun x hx ↦ or_iff_not_imp_left.mpr fun h' ↦
    (wall x h').trans (hx.trans (by norm_num))

/-- For each pitch there is a fan providing both Peel geometry and speed control. -/
theorem exists_geometry (j : Pitch p) :
    ∃ (n : ℕ) (fan : Fan n) (time : Bin n → ℝ) (ends : Finset (Bin n)),
      (Fintype.card (Bin n) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) ∧
      (∀ i j, time i - time j ≤ 4 / p.q) ∧
      (∃ h, PeelGeom p j.Ux.support fan.inside time ends h) ∧
      (∀ walls : Bin n → Cell,
        (∀ i P, P ∉ fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P) →
          Nonempty (Tag.Speed p (j.scene fan time ends walls))) := by
  let c : Frame p := ⟨j.Ix, j.Iy, j.Iw, j.triple⟩
  obtain ⟨g⟩ := c.exists_grid_q846
  refine ⟨g.n, g.fan, g.time, g.ends, g.card_le, g.span,
    ⟨_, g.peel_q846 j.Ux.support_nonneg_apply j.wx⟩, fun walls hw ↦ ?_⟩
  apply Grid.speed_scene (g := g)
  exact {
    time := rfl
    ends := rfl
    anchor := or_tiny j.wy
    letter := or_tiny j.wx
    cone := by
      intro i P h
      simp only [g.fan.mem_cover_iff]
      apply (eventually_all_finite (g.fan.sides i).finite_toSet).mpr
      intro v hv
      exact (P.eventually_inner_ge_iff v 0).mono fun _ h' ↦ h'.mpr (h v hv)
    safe := fun {i} ↦ or_tiny (region := (· ∈ g.fan.inside i)) (hw i)
    endpoint := fun h ↦
      (j.Iw.stable_endpoint.eventually h).mono fun _ hx ↦ ClockSector.endpoint_of.mp hx
    rest := fun h ↦
      ((Momentum.stable_clockHoriz_q846.and j.Iw.stable_endpoint.not).eventually h).mono
        fun _ hx ↦
          let hs := Momentum.clockHoriz_of_q846.mp hx.1
          ⟨hs, fun hw ↦ hx.2 (ClockSector.endpoint_of.mpr ⟨hs, hw⟩)⟩
  }

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Run
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running the integral clock circuit

The integral circuit has nondeterministic split gates; a split over the clock's
cells is controlled through the identity it realizes and the holding polytopes
of the pieces. This file records that contract and defines `Run`, a big-step
semantics for matrix expressions `Expr` over a letter alphabet.

Rather than iterating all paths through a long product of matrices, we compute
on **vectors**. The syntax is a formula (tree, not DAG); a vector already
computed can be input to more than one branch of a subsequent subcomputation.
Each occurrence of a letter block in the syntax thus costs just one fresh split,
not one per path.

`Run.map` lets us project a run, e.g. to compare with linear cuts in a tag test
or establish free readability modulo an ideal.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {C L : Type} [Fintype C] {R R' : Type} [CommRing R] [CommRing R']

theorem IsSplit.map {hold : C → R → Prop} {x : R} {xs : C → R}
    (hs : IsSplit hold x xs) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c x, hold c x → hold' c (f x)) :
    IsSplit hold' (f x) (fun c => f (xs c)) :=
  ⟨by rw [← map_sum, hs.sum_eq], fun c => hf c _ (hs.held c)⟩

variable [DecidableEq C]

variable {hold : C → R → Prop} {letters : L → R} {e : Expr C L} {x y : C → R}

/-- Map a run along any ring homomorphism preserving confinement. -/
theorem Run.map (h : Run hold letters e x y) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Run hold' (fun l => f (letters l)) e (fun c => f (x c)) (fun c => f (y c)) := by
  induction h with
  | diag z keep x =>
    simp only [map_zsmul]
    exact .diag ..
  | @block dst src l x ys hs =>
    have hmap := hs.map f hf
    rw [map_mul] at hmap
    have heq : (fun c => f ((Pi.single dst (ys dst) : C → R) c)) =
        Pi.single dst (f (ys dst)) := by
      ext c
      simp only [Pi.single_apply, apply_ite f, map_zero]
    rw [heq]
    exact .block (ys := fun c => f (ys c)) hmap
  | add _ _ ih jh =>
    simp only [Pi.add_apply, map_add]
    exact Run.add ih jh
  | mul _ _ ih jh =>
    exact .mul ih jh

/-- Confinement is preserved provided each confinement condition defines an additive subgroup. -/
theorem Run.held (h : Run hold letters e x y) (hx : ∀ c, hold c (x c))
    (hz : ∀ c, hold c 0)
    (ha : ∀ c u v, hold c u → hold c v → hold c (u + v))
    (hm : ∀ c (n : ℤ) u, hold c u → hold c (n • u)) :
    ∀ c, hold c (y c) := by
  induction h with
  | diag => exact fun c => hm _ _ _ (hx c)
  | block hs =>
    intro c
    rw [Pi.single_apply]
    split
    · subst c
      exact hs.held _
    · exact hz _
  | add _ _ ih jh => exact fun c => ha _ _ _ (ih hx c) (jh hx c)
  | mul _ _ ih jh => exact ih (jh hx)

theorem Trace.map {anchor : R} {ends : Finset C} {r : R}
    (h : Trace hold letters anchor e ends r) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Trace hold' (fun l => f (letters l)) (f anchor) e ends (f r) := by
  obtain ⟨_, _, hs, hr, rfl⟩ := h
  exact ⟨_, _, hs.map f hf, hr.map f hf, map_sum f _ _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Square
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amalgamation of births

The pushout of two extensions has label space the pullback of the
label spaces. Such squares paste, are unique up to isomorphism (hence
determine the price), and exist subject to surjectivity. This proves

* `Nominal.of_exists`: any presentation of the contextual extension
  suffices to check the estimate
* `Born.trans`: composition adds errors
* `Born.push`: stability under extension.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

theorem Hom.price_eq (f : Hom S T) (hf : Surjective f)
    (hr : ∀ ⦃s x y⦄, S.center.rel s (f x) (f y) → T.center.rel s x y)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center S.view = p.center T.view := by
  have hi : Injective f := by
    intro x y hxy
    have : T.center.rel 0 x y := hr (by rw [hxy])
    exact this.2 rfl
  let e := Equiv.ofBijective f ⟨hi, hf⟩
  have h : S.center.comap e = T.center := le_antisymm f.map (fun _ _ _ hxy => hr hxy)
  symm
  unfold Price.center
  rw [p.cost_equiv e h (T := 1) (U := 1) (fun _ => rfl)]

namespace Square

variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}

theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁

theorem inj (hs : Square f g h i) {x y} (ht : h x = h y) (hu : i x = i y) :
    x = y := by
  have := hs.rel (s := 0) (x := x) (y := y) (by rw [ht]) (by rw [hu])
  exact this.2 rfl

theorem paste {f' : Hom T T'} {h' : Hom T' V'} {i' : Hom V V'}
    (hs : Square f g h i) (hs' : Square f' h h' i') :
    Square (f.trans f') g h' (i.trans i') where
  comm x := by rw [Hom.trans_apply, hs'.comm, hs.comm]; rfl
  pair x y hxy := by
    obtain ⟨z, hz, hz'⟩ := hs.pair (f' x) y hxy
    obtain ⟨w, hw, hw'⟩ := hs'.pair x z hz.symm
    exact ⟨w, hw, by rw [Hom.trans_apply, hw', hz']⟩
  rel h₁ h₂ := by
    refine hs'.rel h₁ (hs.rel ?_ h₂)
    rw [← hs'.comm, ← hs'.comm]
    exact f'.rel h₁

theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht

theorem price_eq (hs : Square f g h i) {h' : Hom T V'} {i' : Hom U V'}
    (hs' : Square f g h' i') {K : Type} [Field K] (p : ColdPrice K) :
    p.center V.view = p.center V'.view := by
  choose φ hφ iφ using fun x => hs.pair _ _ (hs'.comm x)
  have hr (s) (x y) :
      V.center.rel s (φ x) (φ y) ↔ V'.center.rel s x y := by
    constructor
    · intro hxy
      exact hs'.rel (by rw [← hφ, ← hφ]; exact h.rel hxy)
        (by rw [← iφ, ← iφ]; exact i.rel hxy)
    · intro hxy
      exact hs.rel (by rw [hφ, hφ]; exact h'.rel hxy)
        (by rw [iφ, iφ]; exact i'.rel hxy)
  let e : Hom V V' := ⟨φ, fun _ _ _ => (hr ..).mpr⟩
  refine e.price_eq ?_ (fun _ _ _ => (hr ..).mp) p
  intro x
  obtain ⟨y, hy, hy'⟩ := hs'.pair _ _ (hs.comm x)
  exact ⟨y, hs.inj ((hφ y).trans hy) ((iφ y).trans hy')⟩

theorem exists_of_surjective (g : Hom S U) (hf : Surjective f) :
    ∃ (V : State) (h : Hom T V) (i : Hom U V), Square f g h i := by
  let E := {xy : T.E × U.E // f xy.1 = g xy.2}
  have : Nonempty E := by
    obtain ⟨y⟩ := U.nonempty
    obtain ⟨x, hx⟩ := hf (g y)
    exact ⟨⟨(x, y), hx⟩⟩
  let V := State.mk E (T.center.comap (fun x => x.val.1) ⊔ U.center.comap (fun x => x.val.2))
  let h : Hom T V := ⟨fun x => x.val.1, fun _ _ _ hxy => hxy.1.1⟩
  let i : Hom U V := ⟨fun x => x.val.2, fun _ _ _ hxy => hxy.1.2⟩
  refine ⟨V, h, i, fun x => x.property, fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl⟩, ?_⟩
  intro s x y ht hu
  refine ⟨⟨ht, hu⟩, ?_⟩
  intro hs
  exact Subtype.ext (Prod.ext (ht.2 hs) (hu.2 hs))

end Square

variable {f : Hom S T}

/-- To prove the birth bound it suffices to exhibit a suitable
presentation of each contextual extension (amalgamation) and prove
the bound there. -/
theorem Nominal.of_exists (h : ∀ U (g : Hom S U),
    ∃ (V : State) (j : Hom T V) (i : Hom U V),
      Square f g j i ∧ ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
        p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)) : Nominal f b ε := by
  intro U V g _ _ hs K _ p
  obtain ⟨_, _, _, hs', hp⟩ := h U g
  rw [hs.price_eq hs' p]
  exact hp p

theorem Born.refl (S : State) : Born (.id S) 0 := by
  refine ⟨fun x => ⟨x, rfl⟩, 0, Nominal.of_exists ?_⟩
  intro U g
  exact ⟨_, _, _, (Square.id g).flip, fun _ _ _ => by simp⟩

theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  obtain ⟨hs, b, hb⟩ := h
  refine ⟨hs, b, ?_⟩
  intro _ _ _ _ _ sq _ _ p
  exact ⟨(hb sq p).1, (hb sq p).2.trans (by gcongr)⟩

theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  obtain ⟨hf, b, hb⟩ := hf
  obtain ⟨hg, c, hc⟩ := hg
  refine ⟨hf.comp hg, b + c, Nominal.of_exists ?_⟩
  intro S' i
  obtain ⟨T', h, _, sq⟩ := Square.exists_of_surjective i hf
  obtain ⟨U', _, _, sq'⟩ := Square.exists_of_surjective h hg
  refine ⟨_, _, _, sq.paste sq', ?_⟩
  intro K _ p
  obtain ⟨lb, ub⟩ := hb sq p
  obtain ⟨lb', ub'⟩ := hc sq' p
  exact ⟨by linarith, by linarith⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Birth_Can
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building sequences of births

Convenient proof rules for `Can`. With these rules one can reflect
the linear order of construction in a Lean proof.

A typical step is of the form

    refine h.bind δ ?_ ?_

where `h : Can S ε P`. We must check the budget for the whole
construction is at least ε + δ. Then

    intro T f x hx

gives a signal `x : T.E → A` and a guarantee

    hx : ∀ U g, P U (f.trans g) (x ∘ g)

(which may be tested at the identity); the remaining goal concerns
building in `T` with budget δ. Subsequent manipulations of the signal
in this or later states are by pure functions using `x` pulled back
along the appropriate projections.

Independent constructions can be put together with `Can.pi`.
-/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

variable {S T : State} {A B : Type} {ε δ : ℝ}
variable {P : (T : State) → Hom S T → (T.E → A) → Prop}
variable {Q : (T : State) → Hom S T → (T.E → B) → Prop}

theorem Can.pure (x : S.E → A) (hε : 0 ≤ ε)
    (hx : ∀ T f, P T f (x ∘ f)) : Can S ε P :=
  ⟨S, .id S, (Born.refl S).mono hε, x, hx⟩

theorem Can.bind {budget : ℝ} (h : Can S ε P) (δ : ℝ) (hδ : ε + δ ≤ budget)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T δ (fun U g => Q U (f.trans g))) : Can S budget Q := by
  obtain ⟨T, f, hb, x, hx⟩ := h
  obtain ⟨U, g, hb', y, hy⟩ := k T f x hx
  exact ⟨U, f.trans g, (hb.trans hb').mono hδ, y, hy⟩

/-- Convenient binding with budget bookkeeping delayed by subtraction. -/
theorem Can.thenDo (h : Can S ε P)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T (δ - ε) (fun U g => Q U (f.trans g))) : Can S δ Q :=
  h.bind _ (by linarith) k

/-- Finish by a pure computation on the signal. This may depend
on the original labels too. -/
theorem Can.map (h : Can S ε P) (φ : S.E → A → B)
    (k : ∀ T f x, P T f x → Q T f (fun t => φ (f t) (x t))) :
    Can S ε Q := by
  refine h.thenDo ?_
  intro T f x hx
  exact .pure (fun t => φ (f t) (x t)) (by simp)
    fun U g => k U (f.trans g) (x ∘ g) (hx U g)

theorem Can.weaken {P' : (T : State) → Hom S T → (T.E → A) → Prop}
    (h : Can S ε P) (k : ∀ T f x, P T f x → P' T f x) :
    Can S ε P' :=
  h.map (fun _ x => x) k

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Job
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inputs to a clock job

A job corresponds to a single packet, lane and bit. It includes multiple pad signals,
one for each chunk of the possible scale range. There is only one finite window in this version
of the construction; there is no need for a separate pad per window.

This file sets up common inputs (with separate predicates for the different assumptions) for
the integral construction, tag test and peel test.
-/

section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {K : Type} [Field K]

namespace Job

variable {p : Params} {γ : 𝓞 K} {E E' : Type} (j : Job p γ E)

variable {j} {η : ℝ} {T : View Plane E} {T' : View Plane E'}

theorem Held.comap (hj : j.Held T) (f : E' → E) (hf : T.center.comap f ≤ T'.center) :
    (j.comap f).Held T' := by
  refine ⟨hj.1.pull hf, fun l => ?_⟩
  rw [comap_letter]
  exact (hj.2 l).pull hf

end Job

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Certificates
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {E D : Type}

namespace Knows
variable {V : View Plane E} {q : ℕ}
  {G : Type} [AddCommGroup G] {x y : E → G} {f g h : Plane → ℝ}

lemma of_holds_single {a : Plane} (hx : V.center.Holds a x) :
    V.Knows q x (fun P => max ⟪a, P⟫ 0) :=
  .of_holds {a} (by simpa using hx) (by
    intro P
    rcases le_total ⟪a, P⟫ 0 with h | h
    · exact Or.inl (max_le h le_rfl)
    · exact Or.inr ⟨a, by simp, max_le le_rfl h⟩)

lemma sum {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (∑ i ∈ s, x i) f :=
  s.sum_induction x (fun y => V.Knows q y f) (fun _ _ => Knows.add) zero hx

lemma zsmul [Finite G] (hx : V.Knows q x f) (n : ℤ) :
    V.Knows q (n • x) f :=
  hx.map (n • AddMonoidHom.id G)

/-- Recovering a summand where the other summands are known.

Specifically we know `x i` on `h` if at each momentum it is already
known there to the required extent, or else the sum and every other
summand are.
-/
lemma recover {ι : Type*} [Fintype ι] {n : ℕ}
    {x : ι → E → ZMod (q ^ n)} {f : ι → Plane → ℝ}
    (hs : V.Knows q (∑ i, x i) g) (hx : ∀ i, V.Knows q (x i) (f i))
    (i : ι)
    (hh : ∀ P, h P ≤ f i P ∨ (h P ≤ g P ∧ ∀ j, j ≠ i → h P ≤ f j P)) :
    V.Knows q (x i) h := by
  classical
  let a P := if h P ≤ f i P then 0 else h P
  have hs' : V.Knows q (∑ i, x i) a := hs.weaken_pos <| by
    intro P
    unfold a
    split_ifs with hP
    · exact le_sup_right
    · exact le_sup_of_le_left ((hh P).resolve_left hP).1
  have hr : V.Knows q (∑ j ∈ Finset.univ.erase i, x j) a := by
    refine sum fun j hj => (hx j).weaken_pos ?_
    intro P
    unfold a
    split_ifs with hP
    · exact le_sup_right
    · exact le_sup_of_le_left (((hh P).resolve_left hP).2 j (Finset.mem_erase.mp hj).1)
  have hi : V.Knows q (x i) a := by
    simpa using hs'.sub hr
  refine ((hx i).sup hi).weaken ?_
  intro P
  change h P ≤ max (f i P) (a P)
  unfold a
  split_ifs with hP
  · exact le_sup_of_le_left hP
  · exact le_sup_right

end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_CoreTest
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Core of a tag test

We pair a virtual spectral algebra with reduction and a map from the
algebra of label functions. Reduction here can incorporate applying
a field automorphism (e.g. inverse Frobenius of the chosen place), so
there's a single ring map to apply before using the algebra.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace CoreTest

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)

lemma eval_const (c : 𝓞 K) : t.eval (fun _ => c) = algebraMap k A (t.red c) :=
  t.φ.commutes (t.red c)

lemma eval_smul (c : 𝓞 K) (x : E → 𝓞 K) :
    t.eval (c • x) = (t.red c) • t.eval x := by
  change t.eval ((fun _ => c) * x) = _
  rw [map_mul, eval_const, Algebra.smul_def]

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Peel_Propagate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Peeling the clock correction

We must verify the free knowledge required in "Peel". Computations
here take place in the residue ring at the *full* precision of this
requirement, not just in the residue field.

We follow the cell decomposition argument, simplified by projecting
to fast-displacement blocks in the design of the expression itself.
This avoids any need for auxiliary splits. Indeed the expression is
built so as to insert that projection at one of the *pads*. After the
low residue copies, each pad is almost stationary by the clock. Thus
the block operation (multiply by that pad, split, and keep only
the requested output cell) allows reaching the given cell only with
data that are already known to the required precision.

This file is about free knowledge in a run over the residue ring,
not a matrix identity. It is crucial that after building a formula
with the projection in the first place, we no longer need to worry
about justification of the projection in this run. The projected
expression's identity as required for the tag test is dealt with
elsewhere.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace PeelGeom

variable {p : Params} {C : Type} {u : Plane → ℝ} {inside : C → Set Plane}
  {time : C → ℝ} {ends : Finset C} {h : Plane → ℝ}
  (geo : PeelGeom p u inside time ends h)
  {w : C → Plane → ℝ}
  (wbig : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ w i P)

variable {E : Type} {V : View Plane E} {n : ℕ}

include geo wbig

variable (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)

include disj in
/-- Recovering free knowledge of an entire component.
On its cell, subtract the other components from the total. Elsewhere use its wall. -/
private theorem component [Fintype C] {y : E → ZMod (p.q ^ n)} {ys : C → E → ZMod (p.q ^ n)}
    (hs : IsSplit (fun i x => V.Knows p.q x (w i)) y ys) (i : C) {f : Plane → ℝ}
    (hy : V.Knows p.q y f) (hf : ∀ P ∈ inside i, h P ≤ f P) :
    V.Knows p.q (ys i) h := by
  rw [← hs.sum_eq] at hy
  apply hy.recover hs.held
  intro P
  by_cases hP : P ∈ inside i
  · exact Or.inr ⟨hf P hP, fun j hj => (geo.wall P).trans
      (wbig j P fun hP' => hj (disj j i P hP' hP))⟩
  · exact Or.inl ((geo.wall P).trans (wbig i P hP))

variable [NeZero p.q]

variable (wpos : ∀ i P, 0 ≤ w i P)
include wpos

/-- Once the low residue copies are available, multiplying by a pad cannot
advance an endpoint by a fast displacement in time unless that endpoint is
already known. -/
private theorem mul_pad {src dst : C} (fast : p.a ≤ time dst - time src)
    {x a : E → ZMod (p.q ^ n)} (hx : V.Knows p.q x (w src)) (ha : V.Knows p.q a u)
    (hrevealed : V.Knows p.q a (fun Q => p.V * Q 0)) :
    V.Knows p.q (a * x) ((inside dst).indicator h) := by
  rw [mul_comm]
  refine hx.mul (ha.sup hrevealed) ?_
  intro P Q
  have haQ : h Q ≤ max (u Q) (p.V * Q 0) := (geo.letter Q).trans (le_max_left _ _)
  by_cases hout : P + Q ∈ inside dst
  · rw [Set.indicator_of_mem hout]
    by_cases hin : P ∈ inside src
    · exact (geo.slow src dst fast P Q hin hout).trans (le_add_of_nonneg_left (wpos src P))
    · exact (geo.add P Q).trans (add_le_add ((geo.wall P).trans (wbig src P hin)) haQ)
  · rw [Set.indicator_of_notMem hout]
    exact add_nonneg (wpos src P) ((geo.nonneg Q).trans haQ)

variable [Fintype C] [DecidableEq C]
    {operand : Letter p.B → E → ZMod (p.q ^ n)}
    (hu : ∀ l, V.Knows p.q (operand l) u)
    (hr : ∀ j, V.Knows p.q (operand (.pad j)) (fun Q => p.V * Q 0))

include disj hu hr

/-- Free knowledge on `h` propagates through each block operation.
A fast pad block even *creates* such knowledge. -/
private theorem run_free {x y : C → E → ZMod (p.q ^ n)} {e : Expr C (Letter p.B)}
    (run : Run (fun i x => V.Knows p.q x (w i)) operand e x y)
    (walls : ∀ i, V.Knows p.q (x i) (w i))
    (start : (∀ i, V.Knows p.q (x i) h) ∨
      e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src)) :
    ∀ i, V.Knows p.q (y i) h := by
  induction run with
  | diag z keep x =>
    intro i
    rcases start with all | force
    · exact (all i).zsmul _
    · simp only [show z = 0 from force, ite_self, zero_smul]
      exact .zero
  | @block dst src l x ys hs =>
    intro i
    rw [Pi.single_apply]
    split
    · rcases start with all | force
      · have hm : V.Knows p.q (operand l * x src) h :=
          ((hu l).weaken geo.letter).mul (all src) geo.add
        exact component geo wbig disj hs dst hm (fun _ _ => le_rfl)
      · obtain ⟨⟨j, rfl⟩, fast⟩ := force
        exact component geo wbig disj hs dst
          (mul_pad geo wbig wpos fast (walls src) (hu _) (hr j))
          (fun _ hP => by rw [Set.indicator_of_mem hP])
    · exact .zero
  | add _ _ ihf ig =>
    intro i
    exact (ihf walls (start.imp_right And.left) i).add
      (ig walls (start.imp_right And.right) i)
  | mul _ hg ihf ig =>
    apply ihf (hg.held walls (fun _ => .zero)
      (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z))
    rcases start with all | force
    · exact .inl (ig walls (.inl all))
    · rcases force with hf | hg
      · exact .inr hf
      · exact .inl (ig walls (.inr hg))

/-- If all pads are revealed at the low site, the end-cell sum of the correction
is freely readable on the positive-horizontal profile. -/
theorem peel_trace (horiz : ∀ P : Plane, P 0 ≤ p.Z * ‖P‖)
    {e : Expr C (Letter p.B)} {anchor r : E → ZMod (p.q ^ n)}
    (force : e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src))
    (trace : Trace (fun i x => V.Knows p.q x (w i)) operand anchor e ends r) :
    V.Knows p.q r (fun P => max (P 0) 0) := by
  obtain ⟨x, y, init, run, rfl⟩ := trace
  refine .sum fun i hi => ?_
  have confined := run.held init.held (fun _ => .zero)
    (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z)
  have free := run_free geo wbig disj wpos hu hr run init.held (.inr force) i
  apply (free.sup (confined i)).weaken_pos
  intro P
  refine max_le_max ?_ le_rfl
  by_cases hP : P ∈ inside i
  · exact (geo.read i hi P hP).trans (le_max_left _ _)
  · exact (horiz P).trans ((wbig i P hP).trans (le_max_right _ _))

end PeelGeom

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Peel_Job
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_deg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Verification of Peel for one clock job

Given a realization over integer labels, the trace maps to a trace
in the target ring of Peel, and we apply `PeelGeom.peel_trace`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped NumberField

private theorem ec57841_928_1_14 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2

private theorem ec57841_928_1_20 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1000) (@instOfNatAtLeastTwo Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec57841_928_1_14 p).2

private theorem ec57841_928_1_52 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec57841_928_1_28) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec57841_928_1_28 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec57841_928_1_28

private theorem ec57841_928_1_101 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1

private theorem ec57841_928_1_106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec57841_928_1_30)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ec57841_928_1_30) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec57841_928_1_30

private theorem ec57841_928_1_111 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) ec57841_928_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 637628) ec57841_928_1_80

private theorem ec57841_928_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec57841_928_1_83) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5612) ec57841_928_1_83

private theorem ec57841_928_1_118 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) ec57841_928_1_80), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 s ec57841_928_1_80 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 637628) ec57841_928_1_80

private theorem ec57841_928_1_122 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) ec57841_928_1_80) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 637628) ec57841_928_1_80 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 637628) ec57841_928_1_80

private theorem ec57841_928_1_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) ec57841_928_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 637628) ec57841_928_1_80

private theorem ec57841_928_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec57841_928_1_83) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5612) ec57841_928_1_83

private theorem ec57841_928_1_127 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec57841_928_1_83), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 s ec57841_928_1_83 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5612) ec57841_928_1_83

private theorem ec57841_928_1_134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57841_928_1_40 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57841_928_1_40 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57841_928_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec57841_928_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57841_928_1_40 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57841_928_1_40 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57841_928_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec57841_928_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57841_928_1_40 p) → @LE.le Real Real.instLE (ec57841_928_1_40 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57841_928_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57841_928_1_40 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec57841_928_1_40 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec57841_928_1_139 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) ec57841_928_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 637628) ec57841_928_1_80

private theorem ec57841_928_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec57841_928_1_83) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_83 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5612) ec57841_928_1_83

private theorem ec57841_928_1_150 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec57841_928_1_83) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5612) ec57841_928_1_83 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5612) ec57841_928_1_83

private theorem ec57841_928_1_163 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec57841_928_1_28) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec57841_928_1_28 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1

private theorem ec57841_928_1_277 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57841_928_1_29 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57841_928_1_29 p) ec57841_928_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57841_928_1_29 p) ec57841_928_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec57841_928_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57841_928_1_29 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec57841_928_1_29 p) → @LE.le Real Real.instLE (ec57841_928_1_29 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec57841_928_1_29 p) ec57841_928_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec57841_928_1_29 p) ec57841_928_1_30 ((by decide +kernel))).2

private theorem ec57841_928_1_328 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec57841_928_1_292 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec57841_928_1_292 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (ec57841_928_1_14 p).1

private theorem ec57841_928_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec57841_928_1_293 (ec57841_928_1_33 p)) (ec57841_928_1_33 p) Bool.false (nat_lit 1000) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec57841_928_1_293 (ec57841_928_1_33 p) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec57841_928_1_364 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318

private theorem ec57841_928_1_367 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318 ec57841_928_1_39 ec57841_928_1_318 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318

private theorem ec57841_928_1_371 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318

private theorem ec57841_928_1_399 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373 d t :=
  ec57841_928_1_114 ec57841_928_1_373

private theorem ec57841_928_1_401 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372

private theorem ec57841_928_1_402 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_83 d) :=
  ec57841_928_1_140 ec57841_928_1_373

private theorem ec57841_928_1_404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_77 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372

private theorem ec57841_928_1_405 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10712) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10712) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372

private theorem ec57841_928_1_406 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372 ec57841_928_1_77 ec57841_928_1_372 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372

private theorem ec57841_928_1_407 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_83 d) :=
  ec57841_928_1_126 ec57841_928_1_373

private theorem ec57841_928_1_408 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373 ec57841_928_1_83 ec57841_928_1_373 :=
  ec57841_928_1_127 ec57841_928_1_373

private theorem ec57841_928_1_409 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_398 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57841_928_1_398

private theorem ec57841_928_1_410 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_398 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_398 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57841_928_1_398

private theorem ec57841_928_1_411 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57841_928_1_396

private theorem ec57841_928_1_412 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57841_928_1_398

private theorem ec57841_928_1_413 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_396 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_396 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57841_928_1_396

private theorem ec57841_928_1_414 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_396 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57841_928_1_396

private theorem ec57841_928_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p) ec57841_928_1_83 (ec57841_928_1_392 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_127 (ec57841_928_1_392 p)

private theorem ec57841_928_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_83 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_140 (ec57841_928_1_392 p)

private theorem ec57841_928_1_420 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394 ec57841_928_1_83 ec57841_928_1_394 :=
  ec57841_928_1_127 ec57841_928_1_394

private theorem ec57841_928_1_421 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_83 d) :=
  ec57841_928_1_140 ec57841_928_1_394

private theorem ec57841_928_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_83 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_126 (ec57841_928_1_392 p)

private theorem ec57841_928_1_425 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394 d t :=
  ec57841_928_1_114 ec57841_928_1_394

private theorem ec57841_928_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_114 (ec57841_928_1_392 p)

private theorem ec57841_928_1_427 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_83 d) :=
  ec57841_928_1_126 ec57841_928_1_394

private theorem ec57841_928_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_424 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_424 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_424 p)

private theorem ec57841_928_1_429 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57841_928_1_423

private theorem ec57841_928_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_424 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_424 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_424 p)

private theorem ec57841_928_1_432 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_423 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57841_928_1_423

private theorem ec57841_928_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_424 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_424 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_424 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57841_928_1_424 p)

private theorem ec57841_928_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p) ec57841_928_1_83 (ec57841_928_1_400 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_127 (ec57841_928_1_400 p)

private theorem ec57841_928_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_83 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_126 (ec57841_928_1_400 p)

private theorem ec57841_928_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_114 (ec57841_928_1_400 p)

private theorem ec57841_928_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_83 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_140 (ec57841_928_1_400 p)

private theorem ec57841_928_1_446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_442 p)

private theorem ec57841_928_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_442 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_442 p)

private theorem ec57841_928_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_442 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_442 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57841_928_1_442 p)

private theorem ec57841_928_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p) ec57841_928_1_46 (ec57841_928_1_417 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p)

private theorem ec57841_928_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_46 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p)

private theorem ec57841_928_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_46 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p)

private theorem ec57841_928_1_458 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 ec57841_928_1_149 ec57841_928_1_416 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416

private theorem ec57841_928_1_460 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_149 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416

private theorem ec57841_928_1_461 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_144 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415

private theorem ec57841_928_1_462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415

private theorem ec57841_928_1_463 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_144 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415

private theorem ec57841_928_1_464 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7660) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416

private theorem ec57841_928_1_465 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7660) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7660) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7660) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_149 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416

private theorem ec57841_928_1_466 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 ec57841_928_1_144 ec57841_928_1_415 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415

private theorem ec57841_928_1_468 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_467 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_467 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57841_928_1_467

private theorem ec57841_928_1_470 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_467 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57841_928_1_467

private theorem ec57841_928_1_471 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_467 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_467 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_467 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57841_928_1_467

private theorem ec57841_928_1_472 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_459 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_459 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57841_928_1_459

private theorem ec57841_928_1_473 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_467 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_467 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57841_928_1_467

private theorem ec57841_928_1_474 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57841_928_1_459

private theorem ec57841_928_1_475 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_459 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57841_928_1_459

private theorem ec57841_928_1_476 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57841_928_1_467

private theorem ec57841_928_1_477 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_459 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_459 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_459 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57841_928_1_459

private theorem ec57841_928_1_478 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_459 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_459 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57841_928_1_459

private theorem ec57841_928_1_479 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436

private theorem ec57841_928_1_481 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436 ec57841_928_1_76 ec57841_928_1_436 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436

private theorem ec57841_928_1_482 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436

private theorem ec57841_928_1_483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436

private theorem ec57841_928_1_484 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_480 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec57841_928_1_480

private theorem ec57841_928_1_485 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57841_928_1_480

private theorem ec57841_928_1_486 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec57841_928_1_480 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec57841_928_1_480 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57841_928_1_480

private theorem ec57841_928_1_489 :
    @LE.le Real Real.instLE ec57841_928_1_58 ec57841_928_1_307 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57841_928_1_307 ec57841_928_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec57841_928_1_307 ec57841_928_1_58 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec57841_928_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p) ec57841_928_1_80 (ec57841_928_1_457 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_118 (ec57841_928_1_457 p)

private theorem ec57841_928_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2678256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2678256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2678256) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p)

private theorem ec57841_928_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p) ec57841_928_1_79 (ec57841_928_1_456 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p)

private theorem ec57841_928_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2678256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2678256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2678256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_79 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p)

private theorem ec57841_928_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_80 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_111 (ec57841_928_1_457 p)

private theorem ec57841_928_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_80 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_124 (ec57841_928_1_457 p)

private theorem ec57841_928_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_139 (ec57841_928_1_457 p)

private theorem ec57841_928_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2678256) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2678256) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2678256) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_79 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p)

private theorem ec57841_928_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_493 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_493 p)

private theorem ec57841_928_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_498 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_498 p)

private theorem ec57841_928_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_493 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_493 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_493 p)

private theorem ec57841_928_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_493 p)

private theorem ec57841_928_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_498 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_498 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57841_928_1_498 p)

private theorem ec57841_928_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_498 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_498 p)

private theorem ec57841_928_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16324) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_74 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p)

private theorem ec57841_928_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16324) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p)

private theorem ec57841_928_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16324) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16324) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16324) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_74 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p)

private theorem ec57841_928_1_512 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p) ec57841_928_1_74 (ec57841_928_1_488 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p)

private theorem ec57841_928_1_515 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_513 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_513 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_513 p)

private theorem ec57841_928_1_516 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_513 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_513 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_513 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57841_928_1_513 p)

private theorem ec57841_928_1_517 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 321923485532160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 321923485532160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 321923485532160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_115 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p)

private theorem ec57841_928_1_518 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_513 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_513 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_513 p)

private theorem ec57841_928_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) ec57841_928_1_115 (ec57841_928_1_487 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p)

private theorem ec57841_928_1_520 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 321923485532160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 321923485532160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 321923485532160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_115 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p)

private theorem ec57841_928_1_521 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 321923485532160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 321923485532160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 321923485532160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p)

private theorem ec57841_928_1_522 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57841_928_1_514 p)

private theorem ec57841_928_1_523 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_514 p)

private theorem ec57841_928_1_525 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_514 p)

private theorem ec57841_928_1_526 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_514 p)

private theorem ec57841_928_1_527 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_514 p)

private theorem ec57841_928_1_528 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57841_928_1_514 p)

private theorem ec57841_928_1_531 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_80 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_111 (ec57841_928_1_524 p)

private theorem ec57841_928_1_533 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p) ec57841_928_1_80 (ec57841_928_1_524 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_118 (ec57841_928_1_524 p)

private theorem ec57841_928_1_534 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_80 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_124 (ec57841_928_1_524 p)

private theorem ec57841_928_1_535 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_139 (ec57841_928_1_524 p)

private theorem ec57841_928_1_536 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_532 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_532 p)

private theorem ec57841_928_1_537 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20185092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20185092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20185092) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_71 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p)

private theorem ec57841_928_1_539 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p) ec57841_928_1_71 (ec57841_928_1_529 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p)

private theorem ec57841_928_1_540 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20185092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20185092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20185092) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_71 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p)

private theorem ec57841_928_1_541 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_532 p)

private theorem ec57841_928_1_542 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20185092) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20185092) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20185092) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p)

private theorem ec57841_928_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_538 p)

private theorem ec57841_928_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_538 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_538 p)

private theorem ec57841_928_1_545 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318 ec57841_928_1_1 ec57841_928_1_196 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318 ec57841_928_1_1 ec57841_928_1_104 ec57841_928_1_196 ec57841_928_1_367

private theorem ec57841_928_1_548 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1077504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1077504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1077504) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p)

private theorem ec57841_928_1_549 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) ec57841_928_1_130 (ec57841_928_1_530 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p)

private theorem ec57841_928_1_550 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1077504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1077504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1077504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_130 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p)

private theorem ec57841_928_1_553 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1077504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1077504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1077504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_130 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p)

private theorem ec57841_928_1_555 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_551 p)

private theorem ec57841_928_1_556 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_551 p)

private theorem ec57841_928_1_557 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57841_928_1_58) ec57841_928_1_198 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec57841_928_1_58)) (Nat.mul n ec57841_928_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_523 p ec57841_928_1_58 ec57841_928_1_198

private theorem ec57841_928_1_558 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_551 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_551 p)

private theorem ec57841_928_1_559 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_551 p)

private theorem ec57841_928_1_560 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p)

private theorem ec57841_928_1_561 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p) ec57841_928_1_69 (ec57841_928_1_554 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p)

private theorem ec57841_928_1_563 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_69 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p)

private theorem ec57841_928_1_564 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_69 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p)

private theorem ec57841_928_1_565 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57841_928_1_108) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_551 p) y l → @LE.le Real Real.instLE ec57841_928_1_108 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57841_928_1_551 p) ec57841_928_1_108

private theorem ec57841_928_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_562 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_562 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57841_928_1_562 p)

private theorem ec57841_928_1_567 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_562 p)

private theorem ec57841_928_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_562 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_562 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec57841_928_1_562 p)

private theorem ec57841_928_1_570 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373 ec57841_928_1_49 ec57841_928_1_300 :=
  ec57841_928_1_399 ec57841_928_1_49 ec57841_928_1_26 ec57841_928_1_300 ec57841_928_1_408

private theorem ec57841_928_1_571 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372 ec57841_928_1_32 ec57841_928_1_302 :=
  ec57841_928_1_405 ec57841_928_1_32 ec57841_928_1_26 ec57841_928_1_302 ec57841_928_1_406

private theorem ec57841_928_1_572 :
    @LE.le Real Real.instLE ec57841_928_1_58 ec57841_928_1_27 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec57841_928_1_58 ec57841_928_1_307 ec57841_928_1_27 ec57841_928_1_489 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec57841_928_1_27 ec57841_928_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

private theorem ec57841_928_1_573 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394 ec57841_928_1_49 ec57841_928_1_329 :=
  ec57841_928_1_425 ec57841_928_1_49 ec57841_928_1_21 ec57841_928_1_329 ec57841_928_1_420

private theorem ec57841_928_1_574 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p) ec57841_928_1_49 (ec57841_928_1_311 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_426 p ec57841_928_1_49 (ec57841_928_1_70 p) (ec57841_928_1_311 p) (ec57841_928_1_418 p)

private theorem ec57841_928_1_575 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p) ec57841_928_1_49 ec57841_928_1_329 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_439 p ec57841_928_1_49 (ec57841_928_1_70 p) ec57841_928_1_329 (ec57841_928_1_437 p)

private theorem ec57841_928_1_576 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p) ec57841_928_1_16 (ec57841_928_1_155 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p) ec57841_928_1_16 (ec57841_928_1_368 p) (ec57841_928_1_155 p) (ec57841_928_1_453 p)

private theorem ec57841_928_1_577 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 ec57841_928_1_65 ec57841_928_1_369 :=
  ec57841_928_1_462 ec57841_928_1_65 ec57841_928_1_22 ec57841_928_1_369 ec57841_928_1_466

private theorem ec57841_928_1_578 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 ec57841_928_1_72 ec57841_928_1_365 :=
  ec57841_928_1_464 ec57841_928_1_72 ec57841_928_1_25 ec57841_928_1_365 ec57841_928_1_458

private theorem ec57841_928_1_579 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436 ec57841_928_1_43 ec57841_928_1_393 :=
  ec57841_928_1_479 ec57841_928_1_43 ec57841_928_1_26 ec57841_928_1_393 ec57841_928_1_481

private theorem ec57841_928_1_580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_373 ec57841_928_1_7 ec57841_928_1_171 :=
  ec57841_928_1_399 ec57841_928_1_7 ec57841_928_1_25 ec57841_928_1_171 ec57841_928_1_570

private theorem ec57841_928_1_581 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372 ec57841_928_1_4 ec57841_928_1_190 :=
  ec57841_928_1_405 ec57841_928_1_4 ec57841_928_1_22 ec57841_928_1_190 ec57841_928_1_571

private theorem ec57841_928_1_582 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p) ec57841_928_1_34 (ec57841_928_1_314 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_499 p ec57841_928_1_34 (ec57841_928_1_315 p) (ec57841_928_1_314 p) (ec57841_928_1_490 p)

private theorem ec57841_928_1_583 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p) ec57841_928_1_48 (ec57841_928_1_403 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_492 p ec57841_928_1_48 (ec57841_928_1_75 p) (ec57841_928_1_403 p) (ec57841_928_1_494 p)

private theorem ec57841_928_1_584 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_392 p) ec57841_928_1_7 ec57841_928_1_171 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_426 p ec57841_928_1_7 (ec57841_928_1_75 p) ec57841_928_1_171 (ec57841_928_1_574 p)

private theorem ec57841_928_1_585 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p) ec57841_928_1_41 (ec57841_928_1_301 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_510 p ec57841_928_1_41 (ec57841_928_1_379 p) (ec57841_928_1_301 p) (ec57841_928_1_512 p)

private theorem ec57841_928_1_586 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) ec57841_928_1_78 (ec57841_928_1_385 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_521 p ec57841_928_1_78 (ec57841_928_1_278 p) (ec57841_928_1_385 p) (ec57841_928_1_519 p)

private theorem ec57841_928_1_587 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 ec57841_928_1_394 ec57841_928_1_7 ec57841_928_1_171 :=
  ec57841_928_1_425 ec57841_928_1_7 ec57841_928_1_159 ec57841_928_1_171 ec57841_928_1_573

private theorem ec57841_928_1_588 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5612) ec57841_928_1_83 (ec57841_928_1_400 p) ec57841_928_1_7 ec57841_928_1_171 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_439 p ec57841_928_1_7 ec57841_928_1_159 ec57841_928_1_171 (ec57841_928_1_575 p)

private theorem ec57841_928_1_589 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p) ec57841_928_1_34 (ec57841_928_1_397 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_535 p ec57841_928_1_34 (ec57841_928_1_315 p) (ec57841_928_1_397 p) (ec57841_928_1_533 p)

private theorem ec57841_928_1_590 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p) ec57841_928_1_42 (ec57841_928_1_443 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_542 p ec57841_928_1_42 (ec57841_928_1_278 p) (ec57841_928_1_443 p) (ec57841_928_1_539 p)

private theorem ec57841_928_1_591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 ec57841_928_1_37 ec57841_928_1_303 :=
  ec57841_928_1_464 ec57841_928_1_37 ec57841_928_1_27 ec57841_928_1_303 ec57841_928_1_578

private theorem ec57841_928_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 ec57841_928_1_31 ec57841_928_1_304 :=
  ec57841_928_1_462 ec57841_928_1_31 ec57841_928_1_27 ec57841_928_1_304 ec57841_928_1_577

private theorem ec57841_928_1_593 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) ec57841_928_1_64 (ec57841_928_1_491 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_548 p ec57841_928_1_64 ec57841_928_1_24 (ec57841_928_1_491 p) (ec57841_928_1_549 p)

private theorem ec57841_928_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436 ec57841_928_1_6 ec57841_928_1_200 :=
  ec57841_928_1_479 ec57841_928_1_6 ec57841_928_1_307 ec57841_928_1_200 ec57841_928_1_579

private theorem ec57841_928_1_595 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_457 p) ec57841_928_1_18 ec57841_928_1_181 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_499 p ec57841_928_1_18 (ec57841_928_1_81 p) ec57841_928_1_181 (ec57841_928_1_582 p)

private theorem ec57841_928_1_596 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p) ec57841_928_1_45 (ec57841_928_1_430 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_560 p ec57841_928_1_45 (ec57841_928_1_381 p) (ec57841_928_1_430 p) (ec57841_928_1_561 p)

private theorem ec57841_928_1_597 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p) ec57841_928_1_9 (ec57841_928_1_350 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_492 p ec57841_928_1_9 ec57841_928_1_58 (ec57841_928_1_350 p) (ec57841_928_1_583 p)

private theorem ec57841_928_1_598 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p) ec57841_928_1_5 ec57841_928_1_175 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_510 p ec57841_928_1_5 (ec57841_928_1_23 p) ec57841_928_1_175 (ec57841_928_1_585 p)

private theorem ec57841_928_1_599 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) ec57841_928_1_36 (ec57841_928_1_310 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_521 p ec57841_928_1_36 (ec57841_928_1_23 p) (ec57841_928_1_310 p) (ec57841_928_1_586 p)

private theorem ec57841_928_1_600 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 ec57841_928_1_17 ec57841_928_1_202 :=
  ec57841_928_1_464 ec57841_928_1_17 ec57841_928_1_24 ec57841_928_1_202 ec57841_928_1_591

private theorem ec57841_928_1_601 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 ec57841_928_1_12 ec57841_928_1_168 :=
  ec57841_928_1_462 ec57841_928_1_12 ec57841_928_1_21 ec57841_928_1_168 ec57841_928_1_592

private theorem ec57841_928_1_602 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 637628) ec57841_928_1_80 (ec57841_928_1_524 p) ec57841_928_1_18 ec57841_928_1_181 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_535 p ec57841_928_1_18 (ec57841_928_1_317 p) ec57841_928_1_181 (ec57841_928_1_589 p)

private theorem ec57841_928_1_603 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p) ec57841_928_1_13 ec57841_928_1_179 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_542 p ec57841_928_1_13 (ec57841_928_1_381 p) ec57841_928_1_179 (ec57841_928_1_590 p)

private theorem ec57841_928_1_604 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57841_928_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_149 (nat_lit 1)) :=
  ec57841_928_1_465 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7660)) ec57841_928_1_600

private theorem ec57841_928_1_605 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57841_928_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_144 (nat_lit 1)) :=
  ec57841_928_1_461 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148)) ec57841_928_1_601

private theorem ec57841_928_1_606 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) ec57841_928_1_10 ec57841_928_1_177 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_521 p ec57841_928_1_10 (ec57841_928_1_81 p) ec57841_928_1_177 (ec57841_928_1_599 p)

private theorem ec57841_928_1_607 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) ec57841_928_1_44 (ec57841_928_1_312 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_548 p ec57841_928_1_44 (ec57841_928_1_379 p) (ec57841_928_1_312 p) (ec57841_928_1_593 p)

private theorem ec57841_928_1_608 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p) ec57841_928_1_15 ec57841_928_1_169 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_560 p ec57841_928_1_15 (ec57841_928_1_370 p) ec57841_928_1_169 (ec57841_928_1_596 p)

private theorem ec57841_928_1_609 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec57841_928_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_115 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_517 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 321923485532160)) (ec57841_928_1_606 p)

private theorem ec57841_928_1_610 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p)) ec57841_928_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_115 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_520 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 321923485532160)) (ec57841_928_1_606 p)

private theorem ec57841_928_1_611 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) ec57841_928_1_8 ec57841_928_1_203 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_548 p ec57841_928_1_8 (ec57841_928_1_70 p) ec57841_928_1_203 (ec57841_928_1_607 p)

private theorem ec57841_928_1_612 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p)) ec57841_928_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_69 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_564 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec57841_928_1_608 p)

private theorem ec57841_928_1_613 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec57841_928_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec57841_928_1_58)) (Nat.mul (nat_lit 1275) ec57841_928_1_178) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_555 p ec57841_928_1_58 ec57841_928_1_178 (nat_lit 1275) (ec57841_928_1_550 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1077504)) (ec57841_928_1_611 p))

private theorem ec57841_928_1_614 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57841_928_1_104 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec57841_928_1_39 ec57841_928_1_318 (Nat.add ec57841_928_1_211 ec57841_928_1_295) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57841_928_1_104 (nat_lit 0) (ec57841_928_1_56 ec57841_928_1_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec57841_928_1_363) (ec57841_928_1_364 ec57841_928_1_1 ec57841_928_1_104 ec57841_928_1_196 ec57841_928_1_367) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57841_928_1_363 ec57841_928_1_211 ec57841_928_1_295 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57841_928_1_363 ec57841_928_1_117 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec57841_928_1_363 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57841_928_1_58 (nat_lit 0) ec57841_928_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec57841_928_1_363) (ec57841_928_1_371 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec57841_928_1_545) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57841_928_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec57841_928_1_58) ec57841_928_1_104 ec57841_928_1_123 ec57841_928_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec57841_928_1_363 ec57841_928_1_58 ec57841_928_1_73 (nat_lit 1000000) (ec57841_928_1_364 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec57841_928_1_545)) (ec57841_928_1_371 ec57841_928_1_1 ec57841_928_1_104 ec57841_928_1_196 ec57841_928_1_367) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec57841_928_1_104 ec57841_928_1_58 Bool.false (nat_lit 1000000) (nat_lit 0) ec57841_928_1_52)))

private theorem ec57841_928_1_615 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_33 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57841_928_1_104 (ec57841_928_1_33 p) ec57841_928_1_614 (ec57841_928_1_163 p)

private theorem ec57841_928_1_616 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_309 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_308 p) (ec57841_928_1_309 p) ((ec57841_928_1_277 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_33 p) (ec57841_928_1_29 p) (ec57841_928_1_615 p) (ec57841_928_1_101 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec57841_928_1_309 p) (ec57841_928_1_308 p) (ec57841_928_1_106 p))

private theorem ec57841_928_1_617 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_368 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4004) ec57841_928_1_46 (ec57841_928_1_417 p) (Nat.add ec57841_928_1_212 ec57841_928_1_298) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_368 p) (nat_lit 0) (ec57841_928_1_63 ec57841_928_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec57841_928_1_452 p)) (ec57841_928_1_455 p ec57841_928_1_16 (ec57841_928_1_368 p) (ec57841_928_1_155 p) (ec57841_928_1_453 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_452 p) ec57841_928_1_212 ec57841_928_1_298 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_452 p) ec57841_928_1_133 Bool.true (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57841_928_1_452 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_33 p) (nat_lit 0) ec57841_928_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57841_928_1_452 p)) (ec57841_928_1_454 p (nat_lit 1) (ec57841_928_1_33 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec57841_928_1_576 p)) (ec57841_928_1_615 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57841_928_1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec57841_928_1_33 p)) (ec57841_928_1_368 p) ec57841_928_1_125 ec57841_928_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec57841_928_1_452 p) (ec57841_928_1_33 p) ec57841_928_1_68 (nat_lit 1000) (ec57841_928_1_455 p (nat_lit 1) (ec57841_928_1_33 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec57841_928_1_576 p))) (ec57841_928_1_454 p ec57841_928_1_16 (ec57841_928_1_368 p) (ec57841_928_1_155 p) (ec57841_928_1_453 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec57841_928_1_368 p) (ec57841_928_1_33 p) Bool.false (nat_lit 1000) (nat_lit 0) (ec57841_928_1_356 p))))

private theorem ec57841_928_1_618 :
    @LE.le Real Real.instLE ec57841_928_1_97 ec57841_928_1_51 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec57841_928_1_76 ec57841_928_1_436 (Nat.add ec57841_928_1_316 ec57841_928_1_348) ec57841_928_1_97 ec57841_928_1_51 (Nat.mul (nat_lit 297) ec57841_928_1_129) (Nat.mul (nat_lit 128) ec57841_928_1_228) (ec57841_928_1_484 ec57841_928_1_58 ec57841_928_1_129 (nat_lit 297) (ec57841_928_1_482 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec57841_928_1_594)) (ec57841_928_1_485 ec57841_928_1_26 ec57841_928_1_228 (nat_lit 128) (ec57841_928_1_483 ec57841_928_1_43 ec57841_928_1_26 ec57841_928_1_393 ec57841_928_1_481)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57841_928_1_480 ec57841_928_1_316 ec57841_928_1_348 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57841_928_1_480 ec57841_928_1_306 Bool.false (nat_lit 593) (ec57841_928_1_486 ec57841_928_1_58 ec57841_928_1_307 ec57841_928_1_151 ec57841_928_1_170 (ec57841_928_1_483 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec57841_928_1_594) (ec57841_928_1_482 ec57841_928_1_6 ec57841_928_1_307 ec57841_928_1_200 ec57841_928_1_579) ec57841_928_1_489)) (ec57841_928_1_486 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec57841_928_1_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec57841_928_1_26) ec57841_928_1_249 ec57841_928_1_261 (ec57841_928_1_485 ec57841_928_1_307 ec57841_928_1_204 (nat_lit 594) (ec57841_928_1_483 ec57841_928_1_6 ec57841_928_1_307 ec57841_928_1_200 ec57841_928_1_579)) (ec57841_928_1_484 ec57841_928_1_26 ec57841_928_1_216 (nat_lit 256) (ec57841_928_1_482 ec57841_928_1_43 ec57841_928_1_26 ec57841_928_1_393 ec57841_928_1_481)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1))

private theorem ec57841_928_1_619 :
    @LE.le Real Real.instLE ec57841_928_1_108 ec57841_928_1_214 :=
  ec57841_928_1_150 ec57841_928_1_394 ec57841_928_1_469 ec57841_928_1_108 ec57841_928_1_214 ec57841_928_1_174 ec57841_928_1_243 (ec57841_928_1_432 ec57841_928_1_58 ec57841_928_1_141 (nat_lit 1275) (ec57841_928_1_421 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) ec57841_928_1_587)) (ec57841_928_1_429 ec57841_928_1_159 ec57841_928_1_206 (nat_lit 64) (ec57841_928_1_427 ec57841_928_1_7 ec57841_928_1_159 ec57841_928_1_171 ec57841_928_1_573)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57841_928_1_423 ec57841_928_1_333 ec57841_928_1_342 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57841_928_1_423 ec57841_928_1_108 ec57841_928_1_54 ec57841_928_1_173 ec57841_928_1_273 (ec57841_928_1_429 ec57841_928_1_58 ec57841_928_1_113 (nat_lit 1275) (ec57841_928_1_427 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) ec57841_928_1_587)) (ec57841_928_1_432 ec57841_928_1_21 ec57841_928_1_223 (nat_lit 64) (ec57841_928_1_421 ec57841_928_1_49 ec57841_928_1_21 ec57841_928_1_329 ec57841_928_1_420)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7148) ec57841_928_1_144 ec57841_928_1_415 (Nat.add ec57841_928_1_361 ec57841_928_1_546) ec57841_928_1_108 ec57841_928_1_54 (Nat.mul (nat_lit 1275) ec57841_928_1_172) (Nat.mul (nat_lit 64) ec57841_928_1_222) (ec57841_928_1_470 ec57841_928_1_58 ec57841_928_1_172 (nat_lit 1275) (ec57841_928_1_463 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7148)) ec57841_928_1_601)) (ec57841_928_1_476 ec57841_928_1_21 ec57841_928_1_222 (nat_lit 64) (ec57841_928_1_461 ec57841_928_1_12 ec57841_928_1_21 ec57841_928_1_168 ec57841_928_1_592)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec57841_928_1_471 ec57841_928_1_361 ec57841_928_1_546 Bool.false Bool.false (ec57841_928_1_473 ec57841_928_1_341 Bool.false (nat_lit 383) (ec57841_928_1_468 ec57841_928_1_58 ec57841_928_1_27 ec57841_928_1_201 ec57841_928_1_267 ec57841_928_1_605 (ec57841_928_1_463 ec57841_928_1_31 ec57841_928_1_27 ec57841_928_1_304 ec57841_928_1_577) ec57841_928_1_572)) (ec57841_928_1_471 ec57841_928_1_378 ec57841_928_1_450 Bool.false Bool.false (ec57841_928_1_468 ec57841_928_1_102 ec57841_928_1_60 ec57841_928_1_224 ec57841_928_1_297 (ec57841_928_1_476 ec57841_928_1_58 ec57841_928_1_201 (nat_lit 891) ec57841_928_1_605) (ec57841_928_1_470 ec57841_928_1_22 ec57841_928_1_290 (nat_lit 64) (ec57841_928_1_463 ec57841_928_1_65 ec57841_928_1_22 ec57841_928_1_369 ec57841_928_1_466)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 10712) ec57841_928_1_77 ec57841_928_1_372 (Nat.add ec57841_928_1_354 ec57841_928_1_357) ec57841_928_1_102 ec57841_928_1_60 (Nat.mul (nat_lit 891) ec57841_928_1_143) (Nat.mul (nat_lit 64) ec57841_928_1_188) (ec57841_928_1_409 ec57841_928_1_58 ec57841_928_1_143 (nat_lit 891) (ec57841_928_1_401 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10712)) ec57841_928_1_581)) (ec57841_928_1_412 ec57841_928_1_22 ec57841_928_1_188 (nat_lit 64) (ec57841_928_1_404 ec57841_928_1_4 ec57841_928_1_22 ec57841_928_1_190 ec57841_928_1_571)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57841_928_1_398 ec57841_928_1_354 ec57841_928_1_357 Bool.false Bool.false (ec57841_928_1_410 ec57841_928_1_334 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57841_928_1_398 ec57841_928_1_97 ec57841_928_1_51 ec57841_928_1_165 ec57841_928_1_276 (ec57841_928_1_412 ec57841_928_1_58 ec57841_928_1_142 (nat_lit 297) (ec57841_928_1_404 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10712)) ec57841_928_1_581)) (ec57841_928_1_409 ec57841_928_1_26 ec57841_928_1_242 (nat_lit 128) (ec57841_928_1_401 ec57841_928_1_32 ec57841_928_1_26 ec57841_928_1_302 ec57841_928_1_406)) ec57841_928_1_618)) (ec57841_928_1_410 ec57841_928_1_332 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57841_928_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec57841_928_1_26) ec57841_928_1_22 ec57841_928_1_256 ec57841_928_1_182 (ec57841_928_1_412 ec57841_928_1_26 ec57841_928_1_234 (nat_lit 6) (ec57841_928_1_404 ec57841_928_1_32 ec57841_928_1_26 ec57841_928_1_302 ec57841_928_1_406)) (ec57841_928_1_401 ec57841_928_1_4 ec57841_928_1_22 ec57841_928_1_190 ec57841_928_1_571) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 15625) (nat_lit 6) (nat_lit 5) ((by decide +kernel)))))))) (ec57841_928_1_473 ec57841_928_1_444 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57841_928_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57841_928_1_50 ec57841_928_1_22) ec57841_928_1_21 ec57841_928_1_386 ec57841_928_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec57841_928_1_467 ec57841_928_1_50 ec57841_928_1_22 ec57841_928_1_282 ec57841_928_1_281 (ec57841_928_1_476 ec57841_928_1_27 ec57841_928_1_268 (nat_lit 6) (ec57841_928_1_461 ec57841_928_1_31 ec57841_928_1_27 ec57841_928_1_304 ec57841_928_1_577)) (ec57841_928_1_461 ec57841_928_1_65 ec57841_928_1_22 ec57841_928_1_369 ec57841_928_1_466)) (ec57841_928_1_463 ec57841_928_1_12 ec57841_928_1_21 ec57841_928_1_168 ec57841_928_1_592) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) ((by decide +kernel)) ((by decide +kernel))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec57841_928_1_423 ec57841_928_1_326 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57841_928_1_423 ec57841_928_1_21 ec57841_928_1_159 ec57841_928_1_244 ec57841_928_1_176 (ec57841_928_1_427 ec57841_928_1_49 ec57841_928_1_21 ec57841_928_1_329 ec57841_928_1_420) (ec57841_928_1_421 ec57841_928_1_7 ec57841_928_1_159 ec57841_928_1_171 ec57841_928_1_573) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec57841_928_1_104 Bool.false (nat_lit 1000000) (nat_lit 1) ec57841_928_1_52))))

private theorem ec57841_928_1_620 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_442 p) (Nat.add ec57841_928_1_173 ec57841_928_1_237) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_448 p ec57841_928_1_108 ec57841_928_1_214 ec57841_928_1_173 ec57841_928_1_237 (ec57841_928_1_446 p ec57841_928_1_58 ec57841_928_1_113 (nat_lit 1275) (ec57841_928_1_438 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec57841_928_1_588 p))) (ec57841_928_1_447 p ec57841_928_1_159 ec57841_928_1_176 (nat_lit 64) (ec57841_928_1_441 p ec57841_928_1_7 ec57841_928_1_159 ec57841_928_1_171 (ec57841_928_1_575 p))) ec57841_928_1_619

private theorem ec57841_928_1_621 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_442 p) ec57841_928_1_345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_442 p) (Nat.add ec57841_928_1_327 ec57841_928_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_442 p) ec57841_928_1_327 ec57841_928_1_345 Bool.false Bool.false (ec57841_928_1_620 p)

private theorem ec57841_928_1_622 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) (Nat.add ec57841_928_1_390 ec57841_928_1_449) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_559 p ec57841_928_1_390 ec57841_928_1_449 Bool.false Bool.false (ec57841_928_1_556 p ec57841_928_1_383 Bool.false (nat_lit 63) (ec57841_928_1_565 p ec57841_928_1_53 ec57841_928_1_229 ec57841_928_1_296 (ec57841_928_1_613 p) (ec57841_928_1_558 p ec57841_928_1_24 ec57841_928_1_287 (nat_lit 128) (ec57841_928_1_553 p ec57841_928_1_64 ec57841_928_1_24 (ec57841_928_1_491 p) (ec57841_928_1_549 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7660) ec57841_928_1_149 ec57841_928_1_416 (Nat.add ec57841_928_1_360 ec57841_928_1_547) ec57841_928_1_108 ec57841_928_1_53 (Nat.mul (nat_lit 1275) ec57841_928_1_199) (Nat.mul (nat_lit 128) ec57841_928_1_221) (ec57841_928_1_475 ec57841_928_1_58 ec57841_928_1_199 (nat_lit 1275) (ec57841_928_1_460 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7660)) ec57841_928_1_600)) (ec57841_928_1_474 ec57841_928_1_24 ec57841_928_1_221 (nat_lit 128) (ec57841_928_1_465 ec57841_928_1_17 ec57841_928_1_24 ec57841_928_1_202 ec57841_928_1_591)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec57841_928_1_477 ec57841_928_1_360 ec57841_928_1_547 Bool.false Bool.false (ec57841_928_1_478 ec57841_928_1_338 Bool.false (nat_lit 383) (ec57841_928_1_472 ec57841_928_1_58 ec57841_928_1_27 ec57841_928_1_189 ec57841_928_1_258 ec57841_928_1_604 (ec57841_928_1_460 ec57841_928_1_37 ec57841_928_1_27 ec57841_928_1_303 ec57841_928_1_578) ec57841_928_1_572)) (ec57841_928_1_477 ec57841_928_1_382 ec57841_928_1_451 Bool.false Bool.false (ec57841_928_1_472 ec57841_928_1_102 ec57841_928_1_57 ec57841_928_1_220 ec57841_928_1_294 (ec57841_928_1_474 ec57841_928_1_58 ec57841_928_1_189 (nat_lit 891) ec57841_928_1_604) (ec57841_928_1_475 ec57841_928_1_25 ec57841_928_1_283 (nat_lit 128) (ec57841_928_1_460 ec57841_928_1_72 ec57841_928_1_25 ec57841_928_1_365 ec57841_928_1_458)) (ec57841_928_1_150 ec57841_928_1_373 (Nat.add ec57841_928_1_358 ec57841_928_1_355) ec57841_928_1_102 ec57841_928_1_57 (Nat.mul (nat_lit 891) ec57841_928_1_141) (Nat.mul (nat_lit 128) ec57841_928_1_206) (ec57841_928_1_414 ec57841_928_1_58 ec57841_928_1_141 (nat_lit 891) (ec57841_928_1_402 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) ec57841_928_1_580)) (ec57841_928_1_411 ec57841_928_1_25 ec57841_928_1_206 (nat_lit 128) (ec57841_928_1_407 ec57841_928_1_7 ec57841_928_1_25 ec57841_928_1_171 ec57841_928_1_570)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec57841_928_1_396 ec57841_928_1_358 ec57841_928_1_355 Bool.false Bool.false (ec57841_928_1_413 ec57841_928_1_337 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec57841_928_1_396 ec57841_928_1_97 ec57841_928_1_51 ec57841_928_1_180 ec57841_928_1_266 (ec57841_928_1_411 ec57841_928_1_58 ec57841_928_1_113 (nat_lit 297) (ec57841_928_1_407 (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) ec57841_928_1_580)) (ec57841_928_1_414 ec57841_928_1_26 ec57841_928_1_223 (nat_lit 128) (ec57841_928_1_402 ec57841_928_1_49 ec57841_928_1_26 ec57841_928_1_300 ec57841_928_1_408)) ec57841_928_1_618)) (ec57841_928_1_413 ec57841_928_1_340 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57841_928_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57841_928_1_26) ec57841_928_1_25 ec57841_928_1_257 ec57841_928_1_176 (ec57841_928_1_411 ec57841_928_1_26 ec57841_928_1_244 (nat_lit 3) (ec57841_928_1_407 ec57841_928_1_49 ec57841_928_1_26 ec57841_928_1_300 ec57841_928_1_408)) (ec57841_928_1_402 ec57841_928_1_7 ec57841_928_1_25 ec57841_928_1_171 ec57841_928_1_570) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 125) (nat_lit 3) (nat_lit 5) ((by decide +kernel)))))))) (ec57841_928_1_478 ec57841_928_1_440 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec57841_928_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57841_928_1_59 ec57841_928_1_25) ec57841_928_1_24 ec57841_928_1_388 ec57841_928_1_240 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec57841_928_1_459 ec57841_928_1_59 ec57841_928_1_25 ec57841_928_1_288 ec57841_928_1_284 (ec57841_928_1_474 ec57841_928_1_27 ec57841_928_1_265 (nat_lit 3) (ec57841_928_1_465 ec57841_928_1_37 ec57841_928_1_27 ec57841_928_1_303 ec57841_928_1_578)) (ec57841_928_1_465 ec57841_928_1_72 ec57841_928_1_25 ec57841_928_1_365 ec57841_928_1_458)) (ec57841_928_1_460 ec57841_928_1_17 ec57841_928_1_24 ec57841_928_1_202 ec57841_928_1_591) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) ((by decide +kernel)) ((by decide +kernel)))))))))) (ec57841_928_1_556 p ec57841_928_1_434 Bool.false (nat_lit 8191) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57841_928_1_551 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57841_928_1_70 p) ec57841_928_1_24) (ec57841_928_1_379 p) ec57841_928_1_366 ec57841_928_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57841_928_1_551 p) (ec57841_928_1_70 p) ec57841_928_1_24 ec57841_928_1_247 ec57841_928_1_280 (ec57841_928_1_550 p ec57841_928_1_8 (ec57841_928_1_70 p) ec57841_928_1_203 (ec57841_928_1_607 p)) (ec57841_928_1_550 p ec57841_928_1_64 ec57841_928_1_24 (ec57841_928_1_491 p) (ec57841_928_1_549 p))) (ec57841_928_1_553 p ec57841_928_1_44 (ec57841_928_1_379 p) (ec57841_928_1_312 p) (ec57841_928_1_593 p)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec57841_928_1_368 p) (ec57841_928_1_33 p) Bool.false (nat_lit 1000) (nat_lit 1) (ec57841_928_1_356 p) ((by decide +kernel))).1 (ec57841_928_1_615 p))))

private theorem ec57841_928_1_623 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_442 p) (Nat.add ec57841_928_1_327 ec57841_928_1_345) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_621 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_442 p) ec57841_928_1_324 Bool.false (nat_lit 63) (ec57841_928_1_448 p ec57841_928_1_159 (ec57841_928_1_70 p) ec57841_928_1_206 ec57841_928_1_223 (ec57841_928_1_438 p ec57841_928_1_7 ec57841_928_1_159 ec57841_928_1_171 (ec57841_928_1_575 p)) (ec57841_928_1_441 p ec57841_928_1_49 (ec57841_928_1_70 p) ec57841_928_1_329 (ec57841_928_1_437 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec57841_928_1_104 (ec57841_928_1_33 p) (ec57841_928_1_163 p) ec57841_928_1_614)))

private theorem ec57841_928_1_624 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec57841_928_1_108 (ec57841_928_1_132 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_150 (ec57841_928_1_400 p) (Nat.add ec57841_928_1_327 ec57841_928_1_345) ec57841_928_1_108 (ec57841_928_1_132 p) ec57841_928_1_174 (Nat.mul (nat_lit 64) ec57841_928_1_244) (ec57841_928_1_447 p ec57841_928_1_58 ec57841_928_1_141 (nat_lit 1275) (ec57841_928_1_441 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec57841_928_1_588 p))) (ec57841_928_1_446 p (ec57841_928_1_70 p) ec57841_928_1_244 (nat_lit 64) (ec57841_928_1_438 p ec57841_928_1_49 (ec57841_928_1_70 p) ec57841_928_1_329 (ec57841_928_1_437 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec57841_928_1_623 p)

private theorem ec57841_928_1_625 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_424 p) (Nat.add ec57841_928_1_173 ec57841_928_1_273) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_435 p ec57841_928_1_108 (ec57841_928_1_132 p) ec57841_928_1_173 ec57841_928_1_273 (ec57841_928_1_431 p ec57841_928_1_58 ec57841_928_1_113 (nat_lit 1275) (ec57841_928_1_422 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec57841_928_1_584 p))) (ec57841_928_1_428 p (ec57841_928_1_70 p) ec57841_928_1_223 (nat_lit 64) (ec57841_928_1_419 p ec57841_928_1_49 (ec57841_928_1_70 p) (ec57841_928_1_311 p) (ec57841_928_1_418 p))) (ec57841_928_1_624 p)

private theorem ec57841_928_1_626 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_424 p) ec57841_928_1_342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_424 p) (Nat.add ec57841_928_1_333 ec57841_928_1_342) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_424 p) ec57841_928_1_333 ec57841_928_1_342 Bool.false Bool.false (ec57841_928_1_625 p)

private theorem ec57841_928_1_627 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) (Nat.add ec57841_928_1_229 ec57841_928_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_565 p (ec57841_928_1_132 p) ec57841_928_1_229 ec57841_928_1_259 (ec57841_928_1_613 p) (ec57841_928_1_558 p (ec57841_928_1_70 p) ec57841_928_1_231 (nat_lit 64) (ec57841_928_1_553 p ec57841_928_1_8 (ec57841_928_1_70 p) ec57841_928_1_203 (ec57841_928_1_607 p))) (ec57841_928_1_624 p)

private theorem ec57841_928_1_628 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) (Nat.mul (Nat.succ (nat_lit 127)) ec57841_928_1_353) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_556 p ec57841_928_1_353 Bool.false (nat_lit 127) (ec57841_928_1_627 p)

private theorem ec57841_928_1_629 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) ec57841_928_1_552 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) (Nat.add ec57841_928_1_375 ec57841_928_1_552) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_559 p ec57841_928_1_375 ec57841_928_1_552 Bool.false Bool.false (ec57841_928_1_628 p)

private theorem ec57841_928_1_630 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_424 p) (Nat.add ec57841_928_1_333 ec57841_928_1_342) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_626 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_424 p) ec57841_928_1_326 Bool.false (nat_lit 63) (ec57841_928_1_435 p (ec57841_928_1_70 p) (ec57841_928_1_75 p) ec57841_928_1_244 ec57841_928_1_176 (ec57841_928_1_422 p ec57841_928_1_49 (ec57841_928_1_70 p) (ec57841_928_1_311 p) (ec57841_928_1_418 p)) (ec57841_928_1_419 p ec57841_928_1_7 (ec57841_928_1_75 p) ec57841_928_1_171 (ec57841_928_1_574 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57841_928_1_33 p) (ec57841_928_1_29 p) (ec57841_928_1_101 p) (ec57841_928_1_615 p))))

private theorem ec57841_928_1_631 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec57841_928_1_108 (ec57841_928_1_148 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_150 (ec57841_928_1_392 p) ec57841_928_1_469 ec57841_928_1_108 (ec57841_928_1_148 p) ec57841_928_1_174 ec57841_928_1_243 (ec57841_928_1_428 p ec57841_928_1_58 ec57841_928_1_141 (nat_lit 1275) (ec57841_928_1_419 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5612)) (ec57841_928_1_584 p))) (ec57841_928_1_431 p (ec57841_928_1_75 p) ec57841_928_1_206 (nat_lit 64) (ec57841_928_1_422 p ec57841_928_1_7 (ec57841_928_1_75 p) ec57841_928_1_171 (ec57841_928_1_574 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec57841_928_1_630 p)

private theorem ec57841_928_1_632 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_493 p) (Nat.add ec57841_928_1_245 ec57841_928_1_270) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57841_928_1_493 p) ec57841_928_1_108 (ec57841_928_1_148 p) ec57841_928_1_245 ec57841_928_1_270 (ec57841_928_1_504 p ec57841_928_1_58 ec57841_928_1_184 (nat_lit 1275) (ec57841_928_1_495 p ec57841_928_1_9 ec57841_928_1_58 (ec57841_928_1_350 p) (ec57841_928_1_583 p))) (ec57841_928_1_501 p (ec57841_928_1_75 p) ec57841_928_1_225 (nat_lit 64) (ec57841_928_1_500 p ec57841_928_1_48 (ec57841_928_1_75 p) (ec57841_928_1_403 p) (ec57841_928_1_494 p))) (ec57841_928_1_631 p)

private theorem ec57841_928_1_633 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_493 p) (Nat.mul (Nat.succ (nat_lit 499)) ec57841_928_1_349) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_503 p ec57841_928_1_349 Bool.false (nat_lit 499) (ec57841_928_1_632 p)

private theorem ec57841_928_1_634 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_493 p) ec57841_928_1_346 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_493 p) (Nat.add ec57841_928_1_377 ec57841_928_1_346) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_493 p) ec57841_928_1_377 ec57841_928_1_346 Bool.false Bool.false (ec57841_928_1_633 p)

private theorem ec57841_928_1_635 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_493 p) (Nat.add ec57841_928_1_377 ec57841_928_1_346) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_634 p (ec57841_928_1_503 p ec57841_928_1_320 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57841_928_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec57841_928_1_75 p)) (ec57841_928_1_317 p) ec57841_928_1_263 ec57841_928_1_128 (ec57841_928_1_504 p (ec57841_928_1_75 p) ec57841_928_1_241 (nat_lit 500) (ec57841_928_1_495 p ec57841_928_1_48 (ec57841_928_1_75 p) (ec57841_928_1_403 p) (ec57841_928_1_494 p))) (ec57841_928_1_500 p (nat_lit 1) (ec57841_928_1_317 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2678256)) (ec57841_928_1_597 p)) (ec57841_928_1_277 p).2.1))

private theorem ec57841_928_1_636 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec57841_928_1_100 (ec57841_928_1_331 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2678256) ec57841_928_1_79 (ec57841_928_1_456 p) (Nat.add ec57841_928_1_377 ec57841_928_1_346) ec57841_928_1_100 (ec57841_928_1_331 p) (Nat.mul (nat_lit 159375) ec57841_928_1_183) (Nat.mul (nat_lit 16) ec57841_928_1_112) (ec57841_928_1_501 p ec57841_928_1_58 ec57841_928_1_183 (nat_lit 159375) (ec57841_928_1_500 p ec57841_928_1_9 ec57841_928_1_58 (ec57841_928_1_350 p) (ec57841_928_1_583 p))) (ec57841_928_1_504 p (ec57841_928_1_317 p) ec57841_928_1_112 (nat_lit 16) (ec57841_928_1_495 p (nat_lit 1) (ec57841_928_1_317 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2678256)) (ec57841_928_1_597 p))) (nat_lit 3) ((by decide +kernel)) Bool.false (ec57841_928_1_635 p)

private theorem ec57841_928_1_637 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_532 p) (Nat.add ec57841_928_1_205 ec57841_928_1_239) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec57841_928_1_532 p) ec57841_928_1_100 (ec57841_928_1_331 p) ec57841_928_1_205 ec57841_928_1_239 (ec57841_928_1_541 p ec57841_928_1_58 ec57841_928_1_131 (nat_lit 159375) (ec57841_928_1_534 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 637628)) (ec57841_928_1_602 p))) (ec57841_928_1_536 p (ec57841_928_1_317 p) ec57841_928_1_194 (nat_lit 16) (ec57841_928_1_531 p ec57841_928_1_18 (ec57841_928_1_317 p) ec57841_928_1_181 (ec57841_928_1_589 p))) (ec57841_928_1_636 p)

private theorem ec57841_928_1_638 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_532 p) ec57841_928_1_347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_532 p) (Nat.add ec57841_928_1_325 ec57841_928_1_347) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_532 p) ec57841_928_1_325 ec57841_928_1_347 Bool.false Bool.false (ec57841_928_1_637 p)

private theorem ec57841_928_1_639 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_532 p) (Nat.add ec57841_928_1_325 ec57841_928_1_347) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_638 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_532 p) ec57841_928_1_321 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57841_928_1_532 p) (ec57841_928_1_317 p) (ec57841_928_1_315 p) ec57841_928_1_167 ec57841_928_1_250 (ec57841_928_1_534 p ec57841_928_1_18 (ec57841_928_1_317 p) ec57841_928_1_181 (ec57841_928_1_589 p)) (ec57841_928_1_531 p ec57841_928_1_34 (ec57841_928_1_315 p) (ec57841_928_1_397 p) (ec57841_928_1_533 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec57841_928_1_309 p) (ec57841_928_1_308 p) (ec57841_928_1_106 p))))

private theorem ec57841_928_1_640 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec57841_928_1_100 (ec57841_928_1_330 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_122 (ec57841_928_1_524 p) (Nat.add ec57841_928_1_325 ec57841_928_1_347) ec57841_928_1_100 (ec57841_928_1_330 p) ec57841_928_1_187 (Nat.mul (nat_lit 16) ec57841_928_1_236) (ec57841_928_1_536 p ec57841_928_1_58 ec57841_928_1_137 (nat_lit 159375) (ec57841_928_1_531 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 637628)) (ec57841_928_1_602 p))) (ec57841_928_1_541 p (ec57841_928_1_315 p) ec57841_928_1_236 (nat_lit 16) (ec57841_928_1_534 p ec57841_928_1_34 (ec57841_928_1_315 p) (ec57841_928_1_397 p) (ec57841_928_1_533 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec57841_928_1_639 p)

private theorem ec57841_928_1_641 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_498 p) (Nat.add ec57841_928_1_205 ec57841_928_1_260) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_505 p ec57841_928_1_100 (ec57841_928_1_330 p) ec57841_928_1_205 ec57841_928_1_260 (ec57841_928_1_506 p ec57841_928_1_58 ec57841_928_1_131 (nat_lit 159375) (ec57841_928_1_497 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 637628)) (ec57841_928_1_595 p))) (ec57841_928_1_502 p (ec57841_928_1_315 p) ec57841_928_1_250 (nat_lit 16) (ec57841_928_1_496 p ec57841_928_1_34 (ec57841_928_1_315 p) (ec57841_928_1_314 p) (ec57841_928_1_490 p))) (ec57841_928_1_640 p)

private theorem ec57841_928_1_642 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_498 p) ec57841_928_1_344 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_498 p) (Nat.add ec57841_928_1_336 ec57841_928_1_344) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_498 p) ec57841_928_1_336 ec57841_928_1_344 Bool.false Bool.false (ec57841_928_1_641 p)

private theorem ec57841_928_1_643 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_498 p) (Nat.add ec57841_928_1_336 ec57841_928_1_344) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_642 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_498 p) ec57841_928_1_323 Bool.false (nat_lit 15) (ec57841_928_1_505 p (ec57841_928_1_315 p) (ec57841_928_1_81 p) ec57841_928_1_236 ec57841_928_1_194 (ec57841_928_1_497 p ec57841_928_1_34 (ec57841_928_1_315 p) (ec57841_928_1_314 p) (ec57841_928_1_490 p)) (ec57841_928_1_496 p ec57841_928_1_18 (ec57841_928_1_81 p) ec57841_928_1_181 (ec57841_928_1_582 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57841_928_1_309 p) (ec57841_928_1_40 p) (ec57841_928_1_328 p) (ec57841_928_1_616 p))))

private theorem ec57841_928_1_644 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec57841_928_1_100 (ec57841_928_1_116 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_122 (ec57841_928_1_457 p) (Nat.add ec57841_928_1_336 ec57841_928_1_344) ec57841_928_1_100 (ec57841_928_1_116 p) ec57841_928_1_187 (Nat.mul (nat_lit 16) ec57841_928_1_167) (ec57841_928_1_502 p ec57841_928_1_58 ec57841_928_1_137 (nat_lit 159375) (ec57841_928_1_496 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 637628)) (ec57841_928_1_595 p))) (ec57841_928_1_506 p (ec57841_928_1_81 p) ec57841_928_1_167 (nat_lit 16) (ec57841_928_1_497 p ec57841_928_1_18 (ec57841_928_1_81 p) ec57841_928_1_181 (ec57841_928_1_582 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec57841_928_1_643 p)

private theorem ec57841_928_1_645 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.add ec57841_928_1_217 ec57841_928_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_522 p ec57841_928_1_100 (ec57841_928_1_116 p) ec57841_928_1_217 ec57841_928_1_255 (ec57841_928_1_557 p (nat_lit 159375) (ec57841_928_1_609 p)) (ec57841_928_1_527 p (ec57841_928_1_81 p) ec57841_928_1_215 (nat_lit 16) (ec57841_928_1_520 p ec57841_928_1_10 (ec57841_928_1_81 p) ec57841_928_1_177 (ec57841_928_1_599 p))) (ec57841_928_1_644 p)

private theorem ec57841_928_1_646 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.mul (Nat.succ (nat_lit 503316479)) ec57841_928_1_351) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_525 p ec57841_928_1_351 Bool.false (nat_lit 503316479) (ec57841_928_1_645 p)

private theorem ec57841_928_1_647 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) ec57841_928_1_384 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.add ec57841_928_1_376 ec57841_928_1_384) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_526 p ec57841_928_1_376 ec57841_928_1_384 Bool.false Bool.false (ec57841_928_1_646 p)

private theorem ec57841_928_1_648 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_551 p) (Nat.add ec57841_928_1_375 ec57841_928_1_552) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_629 p (ec57841_928_1_622 p)

private theorem ec57841_928_1_649 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec57841_928_1_88 (ec57841_928_1_389 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1077504) ec57841_928_1_130 (ec57841_928_1_530 p) (Nat.add ec57841_928_1_375 ec57841_928_1_552) ec57841_928_1_88 (ec57841_928_1_389 p) (Nat.mul (nat_lit 3825) ec57841_928_1_192) (Nat.mul (nat_lit 128) ec57841_928_1_274) (ec57841_928_1_558 p ec57841_928_1_58 ec57841_928_1_192 (nat_lit 3825) (ec57841_928_1_553 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1077504)) (ec57841_928_1_611 p))) (ec57841_928_1_555 p (ec57841_928_1_379 p) ec57841_928_1_274 (nat_lit 128) (ec57841_928_1_550 p ec57841_928_1_44 (ec57841_928_1_379 p) (ec57841_928_1_312 p) (ec57841_928_1_593 p))) (nat_lit 63) ((by decide +kernel)) Bool.false (ec57841_928_1_648 p)

private theorem ec57841_928_1_650 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_513 p) (Nat.add ec57841_928_1_197 ec57841_928_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_516 p ec57841_928_1_88 (ec57841_928_1_389 p) ec57841_928_1_197 ec57841_928_1_264 (ec57841_928_1_518 p ec57841_928_1_58 ec57841_928_1_146 (nat_lit 3825) (ec57841_928_1_509 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16324)) (ec57841_928_1_598 p))) (ec57841_928_1_515 p (ec57841_928_1_379 p) ec57841_928_1_246 (nat_lit 128) (ec57841_928_1_511 p ec57841_928_1_41 (ec57841_928_1_379 p) (ec57841_928_1_301 p) (ec57841_928_1_512 p))) (ec57841_928_1_649 p)

private theorem ec57841_928_1_651 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_513 p) ec57841_928_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_513 p) (Nat.add ec57841_928_1_339 ec57841_928_1_343) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_513 p) ec57841_928_1_339 ec57841_928_1_343 Bool.false Bool.false (ec57841_928_1_650 p)

private theorem ec57841_928_1_652 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_513 p) (Nat.add ec57841_928_1_339 ec57841_928_1_343) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_651 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_513 p) ec57841_928_1_322 Bool.false (nat_lit 127) (ec57841_928_1_516 p (ec57841_928_1_379 p) (ec57841_928_1_23 p) ec57841_928_1_219 ec57841_928_1_185 (ec57841_928_1_509 p ec57841_928_1_41 (ec57841_928_1_379 p) (ec57841_928_1_301 p) (ec57841_928_1_512 p)) (ec57841_928_1_511 p ec57841_928_1_5 (ec57841_928_1_23 p) ec57841_928_1_175 (ec57841_928_1_585 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec57841_928_1_368 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec57841_928_1_20 p) (ec57841_928_1_617 p))))

private theorem ec57841_928_1_653 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE ec57841_928_1_88 (ec57841_928_1_62 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16324) ec57841_928_1_74 (ec57841_928_1_488 p) (Nat.add ec57841_928_1_339 ec57841_928_1_343) ec57841_928_1_88 (ec57841_928_1_62 p) (Nat.mul (nat_lit 3825) ec57841_928_1_136) (Nat.mul (nat_lit 128) ec57841_928_1_193) (ec57841_928_1_515 p ec57841_928_1_58 ec57841_928_1_136 (nat_lit 3825) (ec57841_928_1_511 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16324)) (ec57841_928_1_598 p))) (ec57841_928_1_518 p (ec57841_928_1_23 p) ec57841_928_1_193 (nat_lit 128) (ec57841_928_1_509 p ec57841_928_1_5 (ec57841_928_1_23 p) ec57841_928_1_175 (ec57841_928_1_585 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec57841_928_1_652 p)

private theorem ec57841_928_1_654 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.add ec57841_928_1_233 ec57841_928_1_289) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_522 p ec57841_928_1_88 (ec57841_928_1_62 p) ec57841_928_1_233 ec57841_928_1_289 (ec57841_928_1_557 p (nat_lit 3825) (ec57841_928_1_609 p)) (ec57841_928_1_527 p (ec57841_928_1_23 p) ec57841_928_1_272 (nat_lit 128) (ec57841_928_1_520 p ec57841_928_1_36 (ec57841_928_1_23 p) (ec57841_928_1_310 p) (ec57841_928_1_586 p))) (ec57841_928_1_653 p)

private theorem ec57841_928_1_655 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.mul (Nat.succ (nat_lit 62914559)) ec57841_928_1_374) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_525 p ec57841_928_1_374 Bool.false (nat_lit 62914559) (ec57841_928_1_654 p)

private theorem ec57841_928_1_656 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.add ec57841_928_1_376 ec57841_928_1_384) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_647 p (ec57841_928_1_655 p)

private theorem ec57841_928_1_657 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) ec57841_928_1_569 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec57841_928_1_514 p) (Nat.add ec57841_928_1_507 ec57841_928_1_569) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec57841_928_1_526 p ec57841_928_1_507 ec57841_928_1_569 Bool.false Bool.true (ec57841_928_1_656 p)

private theorem ec57841_928_1_658 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE ec57841_928_1_58 (ec57841_928_1_370 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE ec57841_928_1_58 (ec57841_928_1_370 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 321923485532160) ec57841_928_1_115 (ec57841_928_1_487 p) (Nat.add ec57841_928_1_507 ec57841_928_1_569) (ec57841_928_1_657 p (ec57841_928_1_526 p ec57841_928_1_391 ec57841_928_1_508 Bool.true Bool.true (ec57841_928_1_525 p ec57841_928_1_380 Bool.true (nat_lit 2047) (ec57841_928_1_528 p (ec57841_928_1_291 p) ec57841_928_1_90 ec57841_928_1_299 ec57841_928_1_248 (ec57841_928_1_523 p (ec57841_928_1_278 p) ec57841_928_1_285 (nat_lit 3932160) (ec57841_928_1_517 p ec57841_928_1_78 (ec57841_928_1_278 p) (ec57841_928_1_385 p) (ec57841_928_1_519 p))) (ec57841_928_1_527 p ec57841_928_1_58 ec57841_928_1_186 (nat_lit 1048577) (ec57841_928_1_610 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20185092) ec57841_928_1_71 (ec57841_928_1_529 p) (Nat.add ec57841_928_1_319 ec57841_928_1_359) (ec57841_928_1_291 p) ec57841_928_1_90 (Nat.mul (nat_lit 3932160) ec57841_928_1_226) (Nat.mul (nat_lit 1048577) ec57841_928_1_135) (ec57841_928_1_544 p (ec57841_928_1_278 p) ec57841_928_1_226 (nat_lit 3932160) (ec57841_928_1_537 p ec57841_928_1_42 (ec57841_928_1_278 p) (ec57841_928_1_443 p) (ec57841_928_1_539 p))) (ec57841_928_1_543 p ec57841_928_1_58 ec57841_928_1_135 (nat_lit 1048577) (ec57841_928_1_540 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20185092)) (ec57841_928_1_603 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_538 p) ec57841_928_1_319 ec57841_928_1_359 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec57841_928_1_538 p) (ec57841_928_1_387 p) ec57841_928_1_90 ec57841_928_1_218 ec57841_928_1_166 (ec57841_928_1_543 p (ec57841_928_1_381 p) ec57841_928_1_164 (nat_lit 65536) (ec57841_928_1_540 p ec57841_928_1_13 (ec57841_928_1_381 p) ec57841_928_1_179 (ec57841_928_1_590 p))) (ec57841_928_1_544 p ec57841_928_1_58 ec57841_928_1_138 (nat_lit 1048577) (ec57841_928_1_537 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20185092)) (ec57841_928_1_603 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4456456) ec57841_928_1_69 (ec57841_928_1_554 p) (Nat.add ec57841_928_1_305 ec57841_928_1_395) (ec57841_928_1_387 p) ec57841_928_1_90 (Nat.mul (nat_lit 65536) ec57841_928_1_227) (Nat.mul (nat_lit 1048577) ec57841_928_1_147) (ec57841_928_1_568 p (ec57841_928_1_381 p) ec57841_928_1_227 (nat_lit 65536) (ec57841_928_1_564 p ec57841_928_1_45 (ec57841_928_1_381 p) (ec57841_928_1_430 p) (ec57841_928_1_561 p))) (ec57841_928_1_567 p ec57841_928_1_58 ec57841_928_1_147 (nat_lit 1048577) (ec57841_928_1_563 p (nat_lit 1) ec57841_928_1_58 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec57841_928_1_608 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec57841_928_1_562 p) ec57841_928_1_305 ec57841_928_1_395 Bool.true Bool.true (ec57841_928_1_566 p (ec57841_928_1_370 p) ec57841_928_1_58 ec57841_928_1_195 ec57841_928_1_120 (ec57841_928_1_563 p ec57841_928_1_15 (ec57841_928_1_370 p) ec57841_928_1_169 (ec57841_928_1_596 p)) (ec57841_928_1_612 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec57841_928_1_58 (ec57841_928_1_370 p) h)) (ec57841_928_1_566 p (ec57841_928_1_387 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57841_928_1_370 p) ec57841_928_1_92) ec57841_928_1_271 ec57841_928_1_313 (ec57841_928_1_567 p (ec57841_928_1_381 p) ec57841_928_1_232 (nat_lit 65536) (ec57841_928_1_563 p ec57841_928_1_45 (ec57841_928_1_381 p) (ec57841_928_1_430 p) (ec57841_928_1_561 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec57841_928_1_562 p) (ec57841_928_1_370 p) ec57841_928_1_92 ec57841_928_1_191 ec57841_928_1_207 (ec57841_928_1_564 p ec57841_928_1_15 (ec57841_928_1_370 p) ec57841_928_1_169 (ec57841_928_1_596 p)) (ec57841_928_1_568 p ec57841_928_1_58 ec57841_928_1_120 (nat_lit 1048576) (ec57841_928_1_612 p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec57841_928_1_370 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec57841_928_1_252 p) ec57841_928_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec57841_928_1_538 p) ec57841_928_1_335 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57841_928_1_538 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec57841_928_1_278 p)) (ec57841_928_1_381 p) ec57841_928_1_269 ec57841_928_1_208 (ec57841_928_1_543 p (ec57841_928_1_278 p) ec57841_928_1_251 (nat_lit 60) (ec57841_928_1_540 p ec57841_928_1_42 (ec57841_928_1_278 p) (ec57841_928_1_443 p) (ec57841_928_1_539 p))) (ec57841_928_1_537 p ec57841_928_1_13 (ec57841_928_1_381 p) ec57841_928_1_179 (ec57841_928_1_590 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec57841_928_1_252 p) ec57841_928_1_35 ((by decide +kernel))).2.2.1)))))) (ec57841_928_1_526 p ec57841_928_1_279 ec57841_928_1_445 Bool.true Bool.false (ec57841_928_1_525 p ec57841_928_1_238 Bool.true (nat_lit 80454564706303) (ec57841_928_1_528 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec57841_928_1_58 (nat_lit 0) ec57841_928_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec57841_928_1_514 p)) (ec57841_928_1_610 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec57841_928_1_525 p ec57841_928_1_433 Bool.false (nat_lit 8053063679) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec57841_928_1_514 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57841_928_1_81 p) (ec57841_928_1_23 p)) (ec57841_928_1_278 p) ec57841_928_1_352 ec57841_928_1_286 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec57841_928_1_514 p) (ec57841_928_1_81 p) (ec57841_928_1_23 p) ec57841_928_1_235 ec57841_928_1_275 (ec57841_928_1_517 p ec57841_928_1_10 (ec57841_928_1_81 p) ec57841_928_1_177 (ec57841_928_1_599 p)) (ec57841_928_1_517 p ec57841_928_1_36 (ec57841_928_1_23 p) (ec57841_928_1_310 p) (ec57841_928_1_586 p))) (ec57841_928_1_520 p ec57841_928_1_78 (ec57841_928_1_278 p) (ec57841_928_1_385 p) (ec57841_928_1_519 p)) ((ec57841_928_1_134 p).2.2.2.2.2.2.2.2.2.2.1 ((ec57841_928_1_134 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_309 p) (ec57841_928_1_40 p) (ec57841_928_1_616 p) (ec57841_928_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec57841_928_1_368 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (ec57841_928_1_617 p) (ec57841_928_1_20 p))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem horiz (p : Params) (P : Plane) : P 0 ≤ p.Z * ‖P‖ := by
  have hZ : 1 ≤ p.Z := by exact (@Classical.byContradiction (@LE.le Real Real.instLE ec57841_928_1_58 (ec57841_928_1_370 p)) (ec57841_928_1_658 p))
  rw [← axis_inner]
  exact (real_inner_le_norm axis P).trans
    (mul_le_mul_of_nonneg_right (by simpa using hZ) (norm_nonneg P))

variable {K : Type} [Field K]
  {p : Params} {γ : 𝓞 K} {E : Type}
  {C : Type} [Fintype C] [DecidableEq C]
  {inside : C → Set Plane} {time : C → ℝ} {ends : Finset C}
  {h : Plane → ℝ} {wall : C → Cell}
  {e : Expr C (Letter p.B)}

/-- Peel on the realized end-cell sum. -/
theorem Job.peel (j : Job p γ E)
    (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)
    (geo : PeelGeom p j.Ux.support inside time ends h)
    (hw : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ (wall i).support P)
    (he : IsCorrection p time e)
    {T : View Plane E} (held : j.Held T) {r : E → 𝓞 K}
    (trace : Trace (fun i => T.center.HoldsOn (wall i)) j.letter j.y e ends r) :
    j.Peel T r := by
  intro n _ red V leV hpad
  let w i : Plane → ℝ := (wall i).support
  have run : Trace (fun i x => V.Knows p.q x (w i)) (fun l => red ∘ j.letter l)
      (red ∘ j.y) e ends (red ∘ r) :=
    trace.map (red.compLeft E) fun _ _ hx => ((hx.mono leV).map red).knows
  refine geo.peel_trace hw disj (fun i => (wall i).support_nonneg) ?_ ?_ (horiz p) he.forces run
  · intro l
    exact (((held.2 l).mono leV).map red).knows
  · intro k
    have hp := View.Knows.of_holds_single (q := p.q) ((hpad k).map red)
    refine hp.weaken fun Q => le_max_of_le_left ?_
    simp [plane_inner]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Cuts
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instCompactSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear matrices attached to angular cuts

Used only within a tag test on a high-digit job (ERH manuscript, §"Commuting operators and
the integral circuit"). These cuts preserve spectral bounds at every tag. Idempotence and
orthogonality are *not* required.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {m : ℕ} {C : Type} [Fintype C]

namespace Cuts

variable {A : SpectralAlgebra k m} {cone : C → Set Momentum} (D : Cuts A cone)

lemma mat_apply (u x : A) (i j : C) :
    D.mat u i j x = D.proj i (u * x) :=
  rfl

open scoped Matrix.Module in
lemma mat_smul_cut [DecidableEq C] (u x : A) :
    D.mat u • D.cut x = D.cut (u * x) := by
  funext i
  simp only [Matrix.Module.smul_apply, Module.End.smul_def, mat_apply, cut]
  rw [← map_sum, ← Finset.mul_sum, D.sum_proj]

end Cuts

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Grades
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.instGradedMonoidProdNatMatrixAddSubgroupPathGrade _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path semantics for the clock potential

Instantiate the additive and multiplicative path calculus `Pot` in the tag test, using
spectra. A component has:

* position (cell);
* degree (number of letter steps from the anchor, upper bound);
* credit (number of tags passed everywhere in the target region for the degree).

All components also respect the forward reachability bound for the degree. A matrix of
grade `(d,c)` sends such signals to signals of degree increased by `d` and credit by `c`,
up to degree `2k`, block by block. This replaces explicit path tracing (§"Displacement
along a contributing path").
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k]

namespace Speed

/-- On the last spectrum, passed tags are bounded by tau (even for an arbitrary
tag index). -/
private lemma credit_le_tau {m i : ℕ} {A : SpectralAlgebra k m} {x : A} {P : Momentum}
    (hp : P ∈ A.spec m x) (h : A.Pass i x P) : i ≤ A.tau x P :=
  h.le_tau (lt_of_not_ge fun hle ↦ h.of_le hle hp).le

variable {p : Params} {C : Type} {s : Scene C}
variable (w : Speed p s) (A : SpectralAlgebra k p.m)

variable {A}

variable (A)

variable [Fintype C] [DecidableEq C]

variable {A} (D : Cuts A s.cone)

omit [DecidableEq C] in
/-- Propagation of the credit bound in a single block. The `gain` hypothesis ensures
that the desired credit increment `c`, if positive, is supplied by the letter and that the
exceptional zero pair doesn't occur. This need only hold along steps in the forward-target
intersection, so it is vacuous if speed estimates exclude such a step. -/
private lemma block
    {i j : C} {n h c : ℕ} {u x : A}
    (hu : A.spec p.m u ⊆ s.letter) (hn : n < 2 * p.k)
    (hx : x ∈ w.state A j n h)
    (gain : ∀ Q P R : Momentum, Q.SumsTo P R → Q ∈ A.spec p.m u →
      P ∈ w.forward n → R ∈ w.target (n + 1) → P ∈ s.cone j → R ∈ s.cone i →
      c = 0 ∨ (Q ≠ 0 ∧ A.Pass c u Q)) :
    D.mat u i j x ∈ w.state A i (n + 1) (h + c) := by
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [D.mat_apply, w.mem_state]
  constructor
  · intro R hR
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
    exact ⟨hi, (w.step hn ha (hu hQ)).1 (hf hP).2⟩
  · intro R hR htarget
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    refine A.pass_mul_of_forall ?_ hprod
    intro Q hQ P hP ha
    have hPtarget := (w.step hn ha (hu hQ)).2 htarget
    have hcredit : h ≤ A.tau x P :=
      credit_le_tau hP (fun hbad ↦ ht hbad hPtarget)
    obtain ⟨hj, hPf⟩ := hf hP
    rcases gain Q P R ha hQ hPf htarget hj hi with rfl | ⟨hne, hpass⟩
    · exact .inl (hcredit.trans (le_max_right _ _))
    · rw [Nat.add_comm h c]
      exact .inr ⟨.inl hne, add_le_add (credit_le_tau hQ hpass) hcredit⟩

lemma grade_letter {u : A} (hu : A.spec p.m u ⊆ s.letter) :
    D.mat u ∈ (w.pot A).grade 1 0 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun _ _ _ _ _ _ _ _ _ ↦ .inl rfl

lemma grade_mid {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hm : ∀ Q ∈ A.spec p.m u, Q ≠ 0 ∧ A.Pass 1 u Q) :
    D.mat u ∈ (w.pot A).grade 1 1 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun Q _ _ _ hQ _ _ _ _ ↦ .inr (hm Q hQ)

lemma grade_lo {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hlo : ∀ Q ∈ A.spec p.m u, Q.s ≤ (↑(p.a / 4) : EReal)) :
    mask (fun i j ↦ p.a ≤ s.time i - s.time j) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hfast
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact ((w.speed hn ha (hu hQ) hf ht hj hi).1 (hlo Q hQ)).not_ge hfast |>.elim
  · exact Submodule.zero_mem _

lemma grade_hi {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hhi : ∀ Q ∈ A.spec p.m u, (↑(4 * p.b) : EReal) ≤ Q.s) :
    mask (fun i j ↦ s.time i - s.time j < p.b) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hslow
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact hslow.not_ge ((w.speed hn ha (hu hQ) hf ht hj hi).2 (hhi Q hQ)) |>.elim
  · exact Submodule.zero_mem _

open scoped Matrix.Module

omit [DecidableEq C] in
private lemma anchor_state {y : A} (hy : A.spec p.m y ⊆ s.anchor) (j : C) :
    D.cut y j ∈ w.state A j 0 0 := by
  rw [w.mem_state]
  constructor
  · intro P hp
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact ⟨hj, w.anchor_forward (hy hyP)⟩
  · rw [A.spec_bot]
    exact Set.empty_subset _

/-- A full-credit matrix gives no contribution at any endpoint. -/
lemma full_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) p.m)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hy0 := w.anchor_state D hy j
  have h := hm i j 0 0 (by omega) _ hy0
  simp only [zero_add, w.mem_state] at h
  intro P hp hep
  exact h.2 hp (w.endpoint_target hep)

/-- A slow matrix (even with no credits required) gives no contribution either.
Indeed, for a block in row `i`, column `j` to contribute, the anchor piece in `j` would
have to contribute somewhere in the target region. But then `gap` forces the time
difference to be large. -/
lemma slow_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) 0)
    (hslow : ∀ i j, M i j ≠ 0 → s.time i - s.time j < 2 * p.k * p.a)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hz : M i j = 0
  · rw [hz, zero_smul]
    exact Submodule.zero_mem _
  intro R hr he
  have hy0 := w.anchor_state D hy j
  have hi := ((w.mem_state.mp (hm i j 0 0 (by omega) _ hy0)).1 hr).1
  have hym : D.cut y j ∈ w.state A j 0 p.m := by
    refine w.mem_state.mpr ⟨(w.mem_state.mp hy0).1, ?_⟩
    intro P hp ht
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact (hslow i j hz).not_ge (w.gap (hy hyP) ht he hj hi)
  have h := hm i j 0 p.m (by omega) _ hym
  simp only [zero_add, add_zero, w.mem_state] at h
  exact h.2 hr (w.endpoint_target he)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Correction
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.instGradedMonoidProdNatMatrixAddSubgroupPathGrade _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_deg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest.project_eval _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying the correction formula in a tag test

Apply the formula's matrix criterion to the `Pot` instance from `Grades`. Split the selected
low letter into three pieces by horizontal cuts. Its middle piece has the positive credit
needed in the criterion, by the low-band condition. The side pieces meet the masked full-credit
conditions by speed, as in §"Eliminating the slow and Keep terms" in the ERH manuscript.

Letter values are normalized here by dividing by powers of `γ`, a scalar unit at the test place.
We scale the matrix conclusion back so that it directly compares to the integral circuit.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {C : Type}

variable {p : Params} {s : Scene C} {A : SpectralAlgebra k p.m} {γ : k} {u : Letter p.B → A}

/-- Normalize letter values for the formula criterion. -/
private lemma normalize (hγ : γ ≠ 0) (h : LetterConditions p s γ u) :
    ∃ v : Letter p.B → A, LetterConditions p s 1 v ∧
      ∀ l, u l = γ ^ l.scaled • v l := by
  refine ⟨fun l ↦ (γ ^ l.scaled)⁻¹ • u l, ?_, ?_⟩
  · exact {
      letter_spec := fun l ↦ (A.spec_smul_subset _ _ _).trans (h.letter_spec l)
      bit_mul := by simpa using h.bit_mul
      low_sub_pad := fun i ↦ by
        simp only [Letter.scaled, pow_one, ← smul_sub, h.low_sub_pad, pow_zero,
          inv_one, one_smul, inv_smul_smul₀ hγ]
      low_pass := by
        obtain ⟨j, hj⟩ := h.low_pass
        exact ⟨j, fun P hlo hhi ↦ (hj P hlo hhi).smul _⟩
    }
  · intro l
    exact (smul_inv_smul₀ (pow_ne_zero _ hγ) _).symm

private lemma apos (p : Params) : 0 < p.a := by
  have hq := p.q_lower
  have hq' : 0 < p.q := by omega
  have hB : 0 < p.B := hq'.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB _).trans_le p.m_lower
  unfold Params.a Params.k
  positivity

variable [Fintype C] [DecidableEq C]

namespace Speed

variable (w : Speed p s) (D : Cuts A s.cone)

/-- Witness the window test for normalized letters. -/
private lemma window_test (h : LetterConditions p s 1 u) :
    Nonempty (WindowTest s.time p.a p.b p.m (fun l ↦ D.mat (u l)) (w.pot A)) := by
  obtain ⟨j, hj⟩ := h.low_pass
  let x := u (.low j)
  have hx := h.letter_spec (.low j)
  obtain ⟨L, R, split, hL, hR⟩ := A.split (EuclideanSpace.single 0 1) (p.a / 4)
  obtain ⟨M, H, split', hM, hH⟩ := A.split (EuclideanSpace.single 0 1) (4 * p.b)
  have hlo : A.spec p.m (L x) ⊆ s.letter := fun _ hp ↦ hx (hL _ _ hp).1
  have hmid : A.spec p.m (M (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hM _ _ hp).1).1
  have hhi : A.spec p.m (H (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hH _ _ hp).1).1
  exact ⟨{
    chunk := j
    lo := D.mat (L x)
    mid := D.mat (M (R x))
    hi := D.mat (H (R x))
    pool := Set.range D.mat
    commute := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact (Commute.all a b).map _
    letter_pool _ := ⟨_, rfl⟩
    lo_pool := ⟨_, rfl⟩
    mid_pool := ⟨_, rfl⟩
    hi_pool := ⟨_, rfl⟩
    idem := by rw [← map_mul, h.bit_mul]
    low_sub_pad i := by rw [← map_sub, h.low_sub_pad, one_smul]
    split := by rw [← map_add, ← map_add, add_assoc, split', split]
    letter_mem l := w.grade_letter D (h.letter_spec l)
    lo_mem := w.grade_letter D hlo
    hi_mem := w.grade_letter D hhi
    mid_mem := by
      apply w.grade_mid D hmid
      intro Q hQ
      have hlow : (↑(p.a / 4) : EReal) ≤ Q.s := (hR _ _ (hM _ _ hQ).1).2
      constructor
      · rintro rfl
        rw [Momentum.zero_s] at hlow
        exact (EReal.coe_pos.mpr (div_pos (apos p) (by norm_num))).not_ge hlow
      · intro hbad
        exact hj Q hlow (hM _ _ hQ).2 (hR _ _ (hM _ _ hbad).1).1
    lo_mask_mem := w.grade_lo D hlo fun _ hp ↦ (hL _ _ hp).2
    hi_mask_mem := w.grade_hi D hhi fun _ hp ↦ (hH _ _ hp).2
  }⟩

open scoped Matrix.Module

include w in
/-- Agreement given by the formula in the spectral model with linear cuts. -/
lemma correction {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    (hγ : γ ≠ 0) (h : LetterConditions p s γ u)
    {y : A} (hy : A.spec p.m y ⊆ s.anchor) (i : C) :
    D.cut (γ ^ p.d • (u .bit * y)) i -
      (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  obtain ⟨v, hv, hu⟩ := normalize hγ h
  let T := fun l ↦ D.mat (v l)
  obtain ⟨X, hX, Y, hY, hid, hslow⟩ :=
    hf.criterion T (w.pot A) (w.window_test D hv).some
  have hu_mat : (fun l ↦ D.mat (u l)) = (fun l ↦ γ ^ l.scaled • T l) := by
    funext l
    rw [hu, map_smul]
  have hbit : u .bit = v .bit := by simpa using hu .bit
  rw [hu_mat, hf.homogeneous.eval_scale, smul_assoc, Pi.smul_apply,
    Cuts.cut, map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [hbit, ← Cuts.cut, ← D.mat_smul_cut]
  change (T .bit • D.cut y) i - (f.eval T • D.cut y) i ∈ _
  rw [← Pi.sub_apply, ← sub_smul, hid, add_smul, Pi.add_apply]
  exact Submodule.add_mem _ (w.full_discard D hy hX i) (w.slow_discard D hy hY hslow i)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Compare
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing actual splits with linear cuts

This is the comparison in the manuscript's lemma "Comparison of the two computations".
Here we compare *before* dividing by powers of `γ`. Up to the maximum degree, discrepancies
don't reach the target region. Splits of a zero input need not be zero. Only the sum identity
and spectral confinement are used, not uniqueness of splits.

Taken together with the correction formula in the linear model, this yields the one-job tag
claim abstracted inside the virtual spectral algebra (`trace_tag`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

open scoped Matrix.Module

variable {k : Type} [Field k] {C : Type} {p : Params} {A : SpectralAlgebra k p.m} {s : Scene C}

namespace Speed

variable (w : Speed p s) (A)

private lemma errors_mono : Monotone (w.errors A) :=
  fun _ _ hn _ hx _ hp ht ↦ hx hp (w.target_anti hn ht)

variable {A} [Fintype C] (D : Cuts A s.cone)

/-- Discrepancy between the linear cut and an actual split. -/
private lemma split_error {y : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) y ys) (i : C) :
    D.proj i y - ys i ∈ w.errors A 0 := by
  classical
  have off {a b : C} (hne : b ≠ a) :
      D.proj a (ys b) ∈ w.errors A 0 := by
    intro P hp ht
    obtain ⟨hp', ha⟩ := D.spec_proj a _ _ hp
    exact hne (w.unique ht (hs.held b hp') ha)
  rw [← D.sum_proj (ys i), ← hs.sum_eq, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h : j = i
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  exact Submodule.sub_mem _ (off h) (off (Ne.symm h))

/-- One block step. -/
private lemma block_error {x v u : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) (u * x) ys)
    (hu : A.spec p.m u ⊆ s.letter)
    {n : ℕ} (hn : n < 2 * p.k) (hx : v - x ∈ w.errors A n) (i : C) :
    D.proj i (u * v) - ys i ∈ w.errors A (n + 1) := by
  rw [← sub_add_sub_cancel (D.proj i (u * v)) (D.proj i (u * x)), ← map_sub, ← mul_sub]
  refine Submodule.add_mem _ ?_
    (w.errors_mono A (Nat.zero_le _) (w.split_error D hs i))
  intro R hr ht
  have hprod := (D.spec_proj i _ _ hr).1
  obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
  exact hx hP ((w.step hn ha (hu hQ)).2 ht)

variable [DecidableEq C] {L : Type}

/-- Through any run, each discrepancy lies in the allowed submodule. -/
private lemma run_error {u : L → A} (hu : ∀ l, A.spec p.m (u l) ⊆ s.letter)
    {e : Expr C L} {x y : C → A} (run : Run (safeHold s A) u e x y)
    {v : C → A} {n : ℕ} (hn : n + e.deg (fun _ ↦ 1) ≤ 2 * p.k)
    (hx : ∀ i, v i - x i ∈ w.errors A n) (i : C) :
    (e.eval (fun l ↦ D.mat (u l)) • v) i - y i ∈ w.errors A (n + e.deg (fun _ ↦ 1)) := by
  induction run generalizing n v i with
  | diag z keep x =>
    rw [Expr.eval, Expr.deg, add_zero, Matrix.Module.smul_apply,
      Fintype.sum_eq_single i, Matrix.diagonal_apply_eq]
    · dsimp only
      by_cases h : keep i = true
      · rw [ite_eq_left h, ite_eq_left h, Int.cast_smul_eq_zsmul, ← smul_sub]
        exact zsmul_mem (hx i) _
      · rw [ite_eq_right h, ite_eq_right h, zero_smul, zero_smul, sub_self]
        exact Submodule.zero_mem _
    · intro j h
      rw [Matrix.diagonal_apply_ne _ (Ne.symm h), zero_smul]
  | @block dst src l x ys hs =>
    rw [Expr.eval, Expr.deg, Matrix.Module.single_smul, ← Pi.sub_apply, ← Pi.single_sub,
      Pi.single_apply]
    split
    · exact w.block_error D hs (hu l) hn (hx src) _
    · exact Submodule.zero_mem _
  | add _ _ ihF ihG =>
    rw [Expr.deg] at hn
    rw [Expr.eval, Expr.deg, add_smul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _
      (w.errors_mono A (Nat.add_le_add_left (le_max_left _ _) n) (ihF (by omega) hx i))
      (w.errors_mono A (Nat.add_le_add_left (le_max_right _ _) n) (ihG (by omega) hx i))
  | @mul F G _ _ _ _ _ ihF ihG =>
    rw [Expr.eval, mul_smul]
    rw [Expr.deg, add_comm (F.deg _) (G.deg _), ← add_assoc] at hn ⊢
    exact ihF hn (ihG (by omega) hx) i

include w D in
/-- Tag verification of one job, inside the spectral algebra.

On endpoints: each end cell of the actual output agrees with that component of the linear cut
of the target; the cut components in other cells can't contribute.

On the remaining horizontal band: all actual end-cell components are ruled out directly by
their walls. This part does not use the comparison. -/
theorem trace_tag {u : Letter p.B → A} {γ : k} (hγ : γ ≠ 0)
    (h : LetterConditions p s γ u) {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    {r : A} (ht : Trace (safeHold s A) u y f s.ends r) :
    A.spec p.m (γ ^ p.d • (u .bit * y) - r) ⊆ s.endpointᶜ ∧
      A.spec p.m r ⊆ s.restᶜ := by
  obtain ⟨x, z, hs, run, rfl⟩ := ht
  let g := γ ^ p.d • (u .bit * y)
  constructor
  · change g - (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    rw [← D.sum_proj g, ← Finset.univ_inter s.ends, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s.ends
    · let v := (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i
      rw [ite_eq_left hi, ← sub_add_sub_cancel _ v]
      refine Submodule.add_mem _ (w.correction D hf hγ h hy i) ?_
      have hn : 0 + f.deg (fun _ ↦ 1) ≤ 2 * p.k := by rw [zero_add]; exact hf.deg
      have herr : v - z i ∈ w.errors A (2 * p.k) :=
        w.errors_mono A hn (w.run_error D h.letter_spec run hn (w.split_error D hs) i)
      intro P hp he
      exact herr hp (w.endpoint_target he)
    · rw [ite_eq_right hi, sub_zero]
      intro P hp he
      exact hi (w.mem_ends he (D.spec_proj _ _ _ hp).2)
  · have held : ∀ i, safeHold s A i (z i) :=
      run.held hs.held
        (fun i ↦ (confined A p.m (s.safe i)).zero_mem)
        (fun i _ _ ↦ (confined A p.m (s.safe i)).add_mem)
        (fun i n _ ↦ (confined A p.m (s.safe i)).smul_of_tower_mem n)
    change (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    intro P hp hr
    exact w.not_safe hr hi (held i hp)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Spectral
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest.project_eval _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.norm_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral slicing

Compose affine cuts on a virtual spectral algebra to decompose each element
linearly among bins. Neither idempotence nor commutation of cuts required.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n) {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)

/-- Split any operator whose contribution is confined to the path so far. -/
private lemma decompose_aux {path : Finset Plane} {d : ℕ} (h : f.Search path d)
    (a : Module.End k A)
    (ha : ∀ j x, A.spec j (a x) ⊆ A.spec j x ∩ {P | ∀ v ∈ path, 0 ≤ P.coord v}) :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = a x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} := by
  induction h generalizing a with
  | leaf i hi =>
    refine ⟨fun b => if b = i then a else 0, ?_, ?_⟩
    · intro x
      simp [apply_ite (fun l : Module.End k A => l x)]
    intro b j x
    dsimp only
    split
    next e =>
      subst b
      intro P hp
      exact ⟨(ha j x hp).1, fun v hv => (ha j x hp).2 v (hi hv)⟩
    · simp
  | branch v _ _ _ plus minus =>
    obtain ⟨L, R, hLR, hL, hR⟩ := A.split v 0
    obtain ⟨p, hp, hp'⟩ := minus (L.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hL j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq, Momentum.coord_neg]
        simpa using hc
      · exact (ha j x hp0).2 w hw)
    obtain ⟨q, hq, hq'⟩ := plus (R.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hR j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq]; exact hc
      · exact (ha j x hp0).2 w hw)
    refine ⟨fun i => p i + q i, ?_, ?_⟩
    · intro x
      simpa only [LinearMap.add_apply, Finset.sum_add_distrib, hp, hq,
        LinearMap.comp_apply] using hLR (a x)
    · intro i j x
      exact (A.spec_add j (p i x) (q i x)).trans (Set.union_subset (hp' ..) (hq' ..))

/-- Decompose the identity into bin operators, compatible with every level of spectra. -/
theorem decompose :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} :=
  decompose_aux f A (f.search (n + 2) (Nat.lt_two_pow_self.le)) LinearMap.id (by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Job
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A clock correction job in a tag test

Job tag verification: transport the integral trace through the test map and
apply `Clock.Tag.Speed.trace_tag`.
-/

section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Tag
open Fan (Bin)

variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}

/-- The tag postcondition holds for any trace, assuming holdings,
geometry bounds and correction formula conditions. -/
theorem Job.tag (j : Job p γ E)
    {n : ℕ} {fan : Fan n} {time : Bin n → ℝ} {ends : Finset (Bin n)} {walls : Bin n → Cell}
    {f : Expr (Bin n) (Letter p.B)} {T : View Plane E} {r : E → 𝓞 K}
    (w : Speed p (j.toPitch.scene fan time ends walls))
    (hf : IsCorrection p time f) (held : j.Held T)
    (trace : Trace (fun i ↦ T.center.HoldsOn (walls i)) j.letter j.y f ends r) :
    j.Tag T r := by
  intro k _ A t havail hγ i hlow
  let s := j.toPitch.scene fan time ends walls
  obtain ⟨proj, hsum, hspec⟩ := fan.decompose A
  let D : Cuts A s.cone := ⟨proj, hsum, hspec⟩
  have h : LetterConditions p s (t.red γ) (fun l ↦ t.eval (j.letter l)) := {
    letter_spec := fun l _ hp ↦ havail.eventually_support_le (held.2 l) hp
    bit_mul := by
      change t.eval j.bit * t.eval j.bit = t.eval j.bit
      rw [← map_mul, show j.bit * j.bit = j.bit from funext j.bit_idem]
    low_sub_pad := fun c ↦ by
      change t.eval (γ • j.bit + j.pad c) - t.eval (j.pad c) = t.red γ • t.eval j.bit
      rw [map_add, add_sub_cancel_right, t.eval_smul]
    low_pass := ⟨i, hlow⟩
  }
  have hy : A.spec p.m (t.eval j.y) ⊆ s.anchor :=
    fun _ hp ↦ havail.eventually_support_le held.1 hp
  obtain ⟨hagrees, hrest⟩ := w.trace_tag D hγ h hy hf
    (trace.map t.eval fun _ _ hx _ hp ↦ havail.eventually_support_le hx hp)
  constructor
  · intro P hP
    change A.Pass p.m (t.eval (γ ^ p.d • (j.bit * j.y) - r)) P
    rw [map_sub, t.eval_smul, map_pow, map_mul]
    exact fun hp ↦ hagrees hp hP
  · exact fun _ hh he hp ↦ hrest hp ⟨hh, he⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_JobTheorem
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Putting together a clock job

* Fan and timings by geometry.
* Correction formula by the ordered factorization, interpolation and efficiency arguments.
* Compute integrally. For this step we assume splitting is available.
* On the computation trace, derive both tag and peel guarantees.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- The job theorem, assuming the fan split theorem. -/
theorem jobThm (split : Fan.SplittingThm) : JobThm := by
  intro K _ _
  obtain ⟨b, h⟩ := realization_q846 split K
  refine ⟨b, ?_⟩
  intro p hb γ η pos le S j held small
  obtain ⟨n, fan, time, ends, card, span, ⟨_, peel⟩, speed⟩ := j.toPitch.exists_geometry
  obtain ⟨e, he⟩ := formulaThm_q846 p time card span
  obtain ⟨walls, hw, run⟩ := h p hb fan card he ends pos le S j.letter j.y small.2 small.1
  obtain ⟨speed⟩ := speed walls hw
  refine run.weaken fun T f r hr => ?_
  have held' := held.comap f f.map
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag speed he held' tr,
    (j.comap f).peel (fun _ i _ h h' => fan.unique h (fan.inside_subset_cover i h'))
      peel hw he held' tr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Digit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full digits

Putting together all the pieces of the clock upgrade: given the split theorem, the pulse theorem
and read results, get full digits at all indices.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Primes

/-- Full digit theorem (given splitting, pulse and read results). -/
theorem digit_q846_oai [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo, seeds⟩ := pulse Q hq sa H J
  exact Upgrade.digit_q846 bits_thm_q846 (jobThm split) hq lo seeds

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.digit_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.digit_q846_oai
