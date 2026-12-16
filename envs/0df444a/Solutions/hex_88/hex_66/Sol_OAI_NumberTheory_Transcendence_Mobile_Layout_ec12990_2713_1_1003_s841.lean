-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_1003_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:00:17.567268+00:00
-- url     : https://prove2.me/submissions/15142862-31c7-48a7-b63d-d564a2f67f1a

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_3c.hex_f0.Def_OAIQ841OZ015
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_48.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem rfl' (x : ℝ) : x = x := rfl

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

end OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

private theorem ec99905_7019_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec99905_7019_1_12 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_0 e ec_h0).2

private theorem ec99905_7019_1_13 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_0 e ec_h0).1

private theorem ec99905_7019_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_12 e ec_h0).1

private theorem ec99905_7019_1_19 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_7019_1_42 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) (@LT.lt Real Real.instLT (ec99905_7019_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_7019_1_31 e)

private theorem ec99905_7019_1_46 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_30 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LE.le Real Real.instLE (ec99905_7019_1_30 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_7019_1_30 e)

private theorem ec99905_7019_1_52 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_31 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LE.le Real Real.instLE (ec99905_7019_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_7019_1_31 e)

private theorem ec99905_7019_1_65 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_7019_1_44 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_7019_1_44 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_7019_1_44

private theorem ec99905_7019_1_104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_3 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_32 (ec99905_7019_1_3 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_7019_1_12 e ec_h0).2

private theorem ec99905_7019_1_105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_7019_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_31 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LE.le Real Real.instLE (ec99905_7019_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_52 e ec99905_7019_1_26 ((by decide +kernel))).2

private theorem ec99905_7019_1_106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) ec99905_7019_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) ec99905_7019_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_7019_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_30 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_30 e) → @LE.le Real Real.instLE (ec99905_7019_1_30 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) ec99905_7019_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_46 e ec99905_7019_1_18 ((by decide +kernel))).2

private theorem ec99905_7019_1_107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_7019_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_31 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_31 e) → @LE.le Real Real.instLE (ec99905_7019_1_31 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_31 e) ec99905_7019_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_52 e ec99905_7019_1_15 ((by decide +kernel))).2

private theorem ec99905_7019_1_112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_7019_1_30 e) ec99905_7019_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_7019_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_30 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_106 e).2.1

private theorem ec99905_7019_1_120 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_7019_1_119)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_7019_1_119)) ec99905_7019_1_119) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_7019_1_119

private theorem ec99905_7019_1_122 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_7019_1_119) :=
  ec99905_7019_1_120.1

private theorem ec99905_7019_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_3 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_3 e) (ec99905_7019_1_104 e ec_h0)

private theorem ec99905_7019_1_136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_7019_1_129 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_7019_1_129 e))) (ec99905_7019_1_129 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_7019_1_129 e)

private theorem ec99905_7019_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_7019_1_129 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_136 e).1

private theorem ec99905_7019_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LT.lt Real Real.instLT (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)

private theorem ec99905_7019_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LT.lt Real Real.instLT (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)

private theorem ec99905_7019_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_127 e) → @LE.le Real Real.instLE (ec99905_7019_1_127 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_127 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_151 e).2.2.2.2

private theorem ec99905_7019_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_133 e) → @LE.le Real Real.instLE (ec99905_7019_1_133 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_3 e) → @LE.le Real Real.instLE (ec99905_7019_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_3 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_7019_1_153 e).2.2.2.2

private theorem ec99905_7019_1_194 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 ec99905_7019_1_16 ec99905_7019_1_177 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177

private theorem ec99905_7019_1_195 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177

private theorem ec99905_7019_1_196 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_16 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177

private theorem ec99905_7019_1_197 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_7019_1_193 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_7019_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_7019_1_193

private theorem ec99905_7019_1_198 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_7019_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_7019_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_7019_1_193

private theorem ec99905_7019_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_7019_1_216 e)

private theorem ec99905_7019_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_31 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_137 e) (ec99905_7019_1_31 e) (ec99905_7019_1_139 e) (ec99905_7019_1_14 e ec_h0)

private theorem ec99905_7019_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) ec99905_7019_1_40 (ec99905_7019_1_215 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

private theorem ec99905_7019_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_40 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

private theorem ec99905_7019_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

private theorem ec99905_7019_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_40 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e)

private theorem ec99905_7019_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_7019_1_236 e)

private theorem ec99905_7019_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_7019_1_163 e) (ec99905_7019_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_163 e) (ec99905_7019_1_163 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_7019_1_163 e) (ec99905_7019_1_163 e)

private theorem ec99905_7019_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LT.lt Real Real.instLT (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_216 e) → @LE.le Real Real.instLE (ec99905_7019_1_216 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_7019_1_163 e) → @LE.le Real Real.instLE (ec99905_7019_1_163 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_163 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_216 e) (ec99905_7019_1_163 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_7019_1_163 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_223 e (ec99905_7019_1_163 e)

private theorem ec99905_7019_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_70 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

private theorem ec99905_7019_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

private theorem ec99905_7019_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_70 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

private theorem ec99905_7019_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) ec99905_7019_1_70 (ec99905_7019_1_253 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)

private theorem ec99905_7019_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_261 e) (ec99905_7019_1_261 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_7019_1_261 e)

private theorem ec99905_7019_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_263 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_263 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_7019_1_263 e)

private theorem ec99905_7019_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_127 e) (ec99905_7019_1_3 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_151 e).1 ((ec99905_7019_1_107 e).1 (ec99905_7019_1_224 e ec_h0)) (ec99905_7019_1_104 e ec_h0)

private theorem ec99905_7019_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_7019_1_133 e) (ec99905_7019_1_3 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_7019_1_153 e).1 ((ec99905_7019_1_105 e).1 (ec99905_7019_1_224 e ec_h0)) (ec99905_7019_1_104 e ec_h0)

private theorem ec99905_7019_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_20 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)

private theorem ec99905_7019_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_20 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)

private theorem ec99905_7019_1_293 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 ec99905_7019_1_4 ec99905_7019_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 ec99905_7019_1_4 ec99905_7019_1_124 ec99905_7019_1_77 ec99905_7019_1_194

private theorem ec99905_7019_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) ec99905_7019_1_20 (ec99905_7019_1_283 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)

private theorem ec99905_7019_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) ec99905_7019_1_81 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) (Nat.add ec99905_7019_1_81 l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_7019_1_292 e) ec99905_7019_1_81

private theorem ec99905_7019_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) ec99905_7019_1_25 (ec99905_7019_1_187 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_240 e ec99905_7019_1_25 (ec99905_7019_1_50 e) (ec99905_7019_1_187 e) (ec99905_7019_1_238 e)

private theorem ec99905_7019_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) ec99905_7019_1_41 ec99905_7019_1_209 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_264 e ec99905_7019_1_41 (ec99905_7019_1_145 e) ec99905_7019_1_209 (ec99905_7019_1_266 e)

private theorem ec99905_7019_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) ec99905_7019_1_6 ec99905_7019_1_82 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_240 e ec99905_7019_1_6 (ec99905_7019_1_145 e) ec99905_7019_1_82 (ec99905_7019_1_314 e)

private theorem ec99905_7019_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_38 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

private theorem ec99905_7019_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) ec99905_7019_1_38 (ec99905_7019_1_325 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

private theorem ec99905_7019_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

private theorem ec99905_7019_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_38 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)

private theorem ec99905_7019_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) ec99905_7019_1_1 (ec99905_7019_1_247 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) ec99905_7019_1_1 (ec99905_7019_1_163 e) (ec99905_7019_1_247 e) (ec99905_7019_1_294 e)

private theorem ec99905_7019_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_20 ec99905_7019_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_291 e ec99905_7019_1_1 (ec99905_7019_1_163 e) (ec99905_7019_1_247 e) (ec99905_7019_1_294 e)

private theorem ec99905_7019_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) ec99905_7019_1_17 ec99905_7019_1_138 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_264 e ec99905_7019_1_17 ec99905_7019_1_124 ec99905_7019_1_138 (ec99905_7019_1_324 e)

private theorem ec99905_7019_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) ec99905_7019_1_11 ec99905_7019_1_78 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_264 e ec99905_7019_1_11 ec99905_7019_1_47 ec99905_7019_1_78 (ec99905_7019_1_340 e)

private theorem ec99905_7019_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e)) ec99905_7019_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_70 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_265 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_7019_1_345 e)

private theorem ec99905_7019_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) (Nat.add (nat_lit 0) ec99905_7019_1_60) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_7019_1_292 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_163 e) (nat_lit 0) ec99905_7019_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_7019_1_292 e)) (ec99905_7019_1_290 e ec99905_7019_1_1 (ec99905_7019_1_163 e) (ec99905_7019_1_247 e) (ec99905_7019_1_294 e)) ((ec99905_7019_1_156 e).1 (ec99905_7019_1_42 e ec99905_7019_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1 (ec99905_7019_1_123 e ec_h0))

private theorem ec99905_7019_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

private theorem ec99905_7019_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

private theorem ec99905_7019_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835680921004699472739696640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835680921004699472739696640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835680921004699472739696640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

private theorem ec99905_7019_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_164 (ec99905_7019_1_352 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)

private theorem ec99905_7019_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_7019_1_354 e)

private theorem ec99905_7019_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) ec99905_7019_1_32 ec99905_7019_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_7019_1_32) (Nat.mul n ec99905_7019_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_362 e ec99905_7019_1_32 ec99905_7019_1_169

private theorem ec99905_7019_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) ec99905_7019_1_22 (ec99905_7019_1_308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_330 e ec99905_7019_1_22 (ec99905_7019_1_304 e) (ec99905_7019_1_308 e) (ec99905_7019_1_329 e)

private theorem ec99905_7019_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) ec99905_7019_1_5 (ec99905_7019_1_275 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_330 e ec99905_7019_1_5 (ec99905_7019_1_162 e) (ec99905_7019_1_275 e) (ec99905_7019_1_369 e)

private theorem ec99905_7019_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e)) (ec99905_7019_1_261 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_38 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_328 e (nat_lit 1) (ec99905_7019_1_261 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_7019_1_371 e)

private theorem ec99905_7019_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_157 (ec99905_7019_1_350 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_157 (ec99905_7019_1_140 e) (ec99905_7019_1_350 e) (ec99905_7019_1_357 e)

private theorem ec99905_7019_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_154 (ec99905_7019_1_348 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_154 (ec99905_7019_1_188 e) (ec99905_7019_1_348 e) (ec99905_7019_1_373 e)

private theorem ec99905_7019_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_51 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_150 (ec99905_7019_1_51 e) (ec99905_7019_1_347 e) (ec99905_7019_1_374 e)

private theorem ec99905_7019_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_150 (ec99905_7019_1_347 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_150 (ec99905_7019_1_51 e) (ec99905_7019_1_347 e) (ec99905_7019_1_374 e)

private theorem ec99905_7019_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_146 (ec99905_7019_1_346 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_146 (ec99905_7019_1_50 e) (ec99905_7019_1_346 e) (ec99905_7019_1_376 e)

private theorem ec99905_7019_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_131 (ec99905_7019_1_341 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_131 (ec99905_7019_1_145 e) (ec99905_7019_1_341 e) (ec99905_7019_1_377 e)

private theorem ec99905_7019_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_125 (ec99905_7019_1_339 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_125 (ec99905_7019_1_220 e) (ec99905_7019_1_339 e) (ec99905_7019_1_378 e)

private theorem ec99905_7019_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_301 ec99905_7019_1_298) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_301 ec99905_7019_1_298 Bool.false Bool.false (ec99905_7019_1_361 e ec99905_7019_1_300 Bool.false (nat_lit 661913599) (ec99905_7019_1_365 e (ec99905_7019_1_188 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_140 e)) ec99905_7019_1_231 ec99905_7019_1_244 (ec99905_7019_1_353 e ec99905_7019_1_154 (ec99905_7019_1_188 e) (ec99905_7019_1_348 e) (ec99905_7019_1_373 e)) (ec99905_7019_1_362 e (ec99905_7019_1_140 e) ec99905_7019_1_234 (nat_lit 10) (ec99905_7019_1_355 e ec99905_7019_1_157 (ec99905_7019_1_140 e) (ec99905_7019_1_350 e) (ec99905_7019_1_357 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_7019_1_128 e) ec99905_7019_1_26 ((by decide +kernel))).2.2.1))

private theorem ec99905_7019_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_170 e) ec99905_7019_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) (Nat.add ec99905_7019_1_213 ec99905_7019_1_173) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_366 e (ec99905_7019_1_220 e) (ec99905_7019_1_170 e) ec99905_7019_1_213 ec99905_7019_1_173 (ec99905_7019_1_355 e ec99905_7019_1_125 (ec99905_7019_1_220 e) (ec99905_7019_1_339 e) (ec99905_7019_1_378 e))

private theorem ec99905_7019_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec99905_7019_1_188 e)) ec99905_7019_1_237 → @Eq Real (ec99905_7019_1_220 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec99905_7019_1_188 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_214 ec99905_7019_1_237) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_220 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec99905_7019_1_188 e)) ec99905_7019_1_214 ec99905_7019_1_237 (ec99905_7019_1_353 e ec99905_7019_1_125 (ec99905_7019_1_220 e) (ec99905_7019_1_339 e) (ec99905_7019_1_378 e))

private theorem ec99905_7019_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_21 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_117 (ec99905_7019_1_21 e) (ec99905_7019_1_338 e) (ec99905_7019_1_379 e)

private theorem ec99905_7019_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_117 (ec99905_7019_1_338 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_117 (ec99905_7019_1_21 e) (ec99905_7019_1_338 e) (ec99905_7019_1_379 e)

private theorem ec99905_7019_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_21 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_117 (ec99905_7019_1_21 e) (ec99905_7019_1_338 e) (ec99905_7019_1_379 e)

private theorem ec99905_7019_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_7019_1_50 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_235 ec99905_7019_1_227) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_7019_1_50 e)) ec99905_7019_1_235 ec99905_7019_1_227 (ec99905_7019_1_353 e ec99905_7019_1_157 (ec99905_7019_1_140 e) (ec99905_7019_1_350 e) (ec99905_7019_1_357 e)) (ec99905_7019_1_362 e (ec99905_7019_1_50 e) ec99905_7019_1_221 (nat_lit 3) (ec99905_7019_1_355 e ec99905_7019_1_146 (ec99905_7019_1_50 e) (ec99905_7019_1_346 e) (ec99905_7019_1_376 e)))

private theorem ec99905_7019_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_235 ec99905_7019_1_227) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_386 e (ec99905_7019_1_46 e ec99905_7019_1_27 ((by decide +kernel))).2.2.1

private theorem ec99905_7019_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_7019_1_160 (ec99905_7019_1_145 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_7019_1_70 (ec99905_7019_1_253 e) (Nat.add ec99905_7019_1_211 ec99905_7019_1_208) ec99905_7019_1_160 (ec99905_7019_1_145 e) (Nat.add ec99905_7019_1_92 ec99905_7019_1_108) (ec99905_7019_1_72 ec99905_7019_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_7019_1_263 e) ec99905_7019_1_47 ec99905_7019_1_135 ec99905_7019_1_92 ec99905_7019_1_108 (ec99905_7019_1_265 e ec99905_7019_1_11 ec99905_7019_1_47 ec99905_7019_1_78 (ec99905_7019_1_340 e)) (ec99905_7019_1_272 e ec99905_7019_1_124 ec99905_7019_1_101 (nat_lit 64) (ec99905_7019_1_265 e ec99905_7019_1_17 ec99905_7019_1_124 ec99905_7019_1_138 (ec99905_7019_1_324 e)))) (ec99905_7019_1_262 e ec99905_7019_1_41 (ec99905_7019_1_145 e) ec99905_7019_1_209 (ec99905_7019_1_266 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_7019_1_268 e ec99905_7019_1_211 ec99905_7019_1_208 Bool.true Bool.true (ec99905_7019_1_268 e ec99905_7019_1_114 ec99905_7019_1_168 Bool.false Bool.true (ec99905_7019_1_271 e ec99905_7019_1_98 Bool.false (nat_lit 9) (ec99905_7019_1_273 e ec99905_7019_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_94 (nat_lit 0) (ec99905_7019_1_262 e ec99905_7019_1_11 ec99905_7019_1_47 ec99905_7019_1_78 (ec99905_7019_1_340 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_7019_1_263 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_7019_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_7019_1_271 e ec99905_7019_1_158 Bool.true (nat_lit 63) (ec99905_7019_1_267 e ec99905_7019_1_134 ec99905_7019_1_49 ec99905_7019_1_111 ec99905_7019_1_95 (ec99905_7019_1_269 e ec99905_7019_1_124 ec99905_7019_1_102 (nat_lit 10) (ec99905_7019_1_262 e ec99905_7019_1_17 ec99905_7019_1_124 ec99905_7019_1_138 (ec99905_7019_1_324 e))) (ec99905_7019_1_272 e ec99905_7019_1_32 ec99905_7019_1_75 (nat_lit 7) (ec99905_7019_1_349 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_7019_1_16 ec99905_7019_1_177 (Nat.add ec99905_7019_1_85 ec99905_7019_1_62) ec99905_7019_1_134 ec99905_7019_1_49 (Nat.mul (nat_lit 10) ec99905_7019_1_69) (Nat.mul (nat_lit 7) ec99905_7019_1_35) (ec99905_7019_1_197 ec99905_7019_1_124 ec99905_7019_1_69 (nat_lit 10) (ec99905_7019_1_196 ec99905_7019_1_4 ec99905_7019_1_124 ec99905_7019_1_77 ec99905_7019_1_194)) (ec99905_7019_1_198 ec99905_7019_1_32 ec99905_7019_1_35 (nat_lit 7) (ec99905_7019_1_195 (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_7019_1_293)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_7019_1_193 ec99905_7019_1_132 ec99905_7019_1_45 ec99905_7019_1_85 ec99905_7019_1_62 (ec99905_7019_1_198 ec99905_7019_1_124 ec99905_7019_1_67 (nat_lit 100) (ec99905_7019_1_195 ec99905_7019_1_4 ec99905_7019_1_124 ec99905_7019_1_77 ec99905_7019_1_194)) (ec99905_7019_1_197 ec99905_7019_1_32 ec99905_7019_1_43 (nat_lit 70) (ec99905_7019_1_196 (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_7019_1_293)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_7019_1_268 e ec99905_7019_1_165 ec99905_7019_1_103 Bool.false Bool.true (ec99905_7019_1_271 e ec99905_7019_1_159 Bool.false (nat_lit 9) (ec99905_7019_1_273 e ec99905_7019_1_54 (ec99905_7019_1_145 e) ec99905_7019_1_97 ec99905_7019_1_110 (ec99905_7019_1_269 e ec99905_7019_1_32 ec99905_7019_1_76 (nat_lit 100000) (ec99905_7019_1_262 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_7019_1_345 e))) (ec99905_7019_1_265 e ec99905_7019_1_41 (ec99905_7019_1_145 e) ec99905_7019_1_209 (ec99905_7019_1_266 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_7019_1_40 (ec99905_7019_1_215 e) (Nat.add ec99905_7019_1_152 ec99905_7019_1_149) ec99905_7019_1_54 (ec99905_7019_1_145 e) (Nat.mul (nat_lit 100000) ec99905_7019_1_63) (ec99905_7019_1_48 ec99905_7019_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_7019_1_236 e) ec99905_7019_1_32 ec99905_7019_1_63 (nat_lit 100000) (ec99905_7019_1_241 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_7019_1_326 e))) (ec99905_7019_1_239 e ec99905_7019_1_6 (ec99905_7019_1_145 e) ec99905_7019_1_82 (ec99905_7019_1_314 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_7019_1_236 e) ec99905_7019_1_152 ec99905_7019_1_149 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_7019_1_236 e) ec99905_7019_1_141 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_7019_1_236 e) ec99905_7019_1_44 (ec99905_7019_1_50 e) ec99905_7019_1_84 ec99905_7019_1_90 (ec99905_7019_1_242 e ec99905_7019_1_32 ec99905_7019_1_64 (nat_lit 100) (ec99905_7019_1_239 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_7019_1_326 e))) (ec99905_7019_1_241 e ec99905_7019_1_25 (ec99905_7019_1_50 e) (ec99905_7019_1_187 e) (ec99905_7019_1_238 e)) (ec99905_7019_1_65 ec99905_7019_1_126 (ec99905_7019_1_50 e) (ec99905_7019_1_65 ec99905_7019_1_119 ec99905_7019_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_7019_1_119 ec99905_7019_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_7019_1_119 ec99905_7019_1_32 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_7019_1_126 ec99905_7019_1_119 ec99905_7019_1_120.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_7019_1_121 (ec99905_7019_1_30 e) (ec99905_7019_1_13 e ec_h0) ec99905_7019_1_122)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_7019_1_236 e) (ec99905_7019_1_71 e) (ec99905_7019_1_145 e) ec99905_7019_1_100 ec99905_7019_1_79 (ec99905_7019_1_242 e (ec99905_7019_1_50 e) ec99905_7019_1_91 (nat_lit 1000) (ec99905_7019_1_239 e ec99905_7019_1_25 (ec99905_7019_1_50 e) (ec99905_7019_1_187 e) (ec99905_7019_1_238 e))) (ec99905_7019_1_241 e ec99905_7019_1_6 (ec99905_7019_1_145 e) ec99905_7019_1_82 (ec99905_7019_1_314 e)) (ec99905_7019_1_112 e)))))) (ec99905_7019_1_271 e ec99905_7019_1_88 Bool.true (nat_lit 999551) (ec99905_7019_1_267 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_32 (nat_lit 0) ec99905_7019_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_7019_1_263 e)) (ec99905_7019_1_349 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_7019_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_129 e) ec99905_7019_1_58 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_129 e) ec99905_7019_1_58) (ec99905_7019_1_145 e) ec99905_7019_1_160 (ec99905_7019_1_19 (nat_lit 64) (ec99905_7019_1_129 e) ec99905_7019_1_32 ((ec99905_7019_1_106 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_121 (ec99905_7019_1_30 e) ec99905_7019_1_122 (ec99905_7019_1_13 e ec_h0)))) (ec99905_7019_1_388 e ec_h0)

private theorem ec99905_7019_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_7019_1_58 (ec99905_7019_1_129 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_7019_1_129 e) ec99905_7019_1_58 (ec99905_7019_1_389 e ec_h0)

private theorem ec99905_7019_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_109 (ec99905_7019_1_335 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_109 (ec99905_7019_1_144 e) (ec99905_7019_1_335 e) (ec99905_7019_1_384 e)

private theorem ec99905_7019_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_144 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_109 (ec99905_7019_1_144 e) (ec99905_7019_1_335 e) (ec99905_7019_1_384 e)

private theorem ec99905_7019_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_144 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_109) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_109 (ec99905_7019_1_144 e) (ec99905_7019_1_335 e) (ec99905_7019_1_384 e)

private theorem ec99905_7019_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6619135999)) ec99905_7019_1_297) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_297 Bool.false (nat_lit 6619135999) (ec99905_7019_1_387 e)

private theorem ec99905_7019_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_21 e)) ec99905_7019_1_210 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e))) (Nat.add ec99905_7019_1_205 ec99905_7019_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_7019_1_354 e) (ec99905_7019_1_144 e) (ec99905_7019_1_21 e) ec99905_7019_1_205 ec99905_7019_1_210 (ec99905_7019_1_392 e)

private theorem ec99905_7019_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_99 (ec99905_7019_1_332 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_99 (ec99905_7019_1_172 e) (ec99905_7019_1_332 e) (ec99905_7019_1_391 e)

private theorem ec99905_7019_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_172 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_99) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_99 (ec99905_7019_1_172 e) (ec99905_7019_1_332 e) (ec99905_7019_1_391 e)

private theorem ec99905_7019_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_99) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_99 (ec99905_7019_1_172 e) (ec99905_7019_1_332 e) (ec99905_7019_1_391 e)

private theorem ec99905_7019_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) ec99905_7019_1_254 → @LE.le Real Real.instLE (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_203 ec99905_7019_1_254) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_359 e (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) ec99905_7019_1_203 ec99905_7019_1_254 (ec99905_7019_1_397 e)

private theorem ec99905_7019_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_93 (ec99905_7019_1_321 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_93 (ec99905_7019_1_129 e) (ec99905_7019_1_321 e) (ec99905_7019_1_396 e)

private theorem ec99905_7019_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_93 (ec99905_7019_1_129 e) (ec99905_7019_1_321 e) (ec99905_7019_1_396 e)

private theorem ec99905_7019_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_129 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_93 (ec99905_7019_1_129 e) (ec99905_7019_1_321 e) (ec99905_7019_1_396 e)

private theorem ec99905_7019_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) ec99905_7019_1_57 ec99905_7019_1_174 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_129 e) ec99905_7019_1_57) (Nat.add ec99905_7019_1_202 ec99905_7019_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_366 e (ec99905_7019_1_129 e) ec99905_7019_1_57 ec99905_7019_1_202 ec99905_7019_1_174 (ec99905_7019_1_402 e)

private theorem ec99905_7019_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_147 e) ec99905_7019_1_200 → @Eq Real (ec99905_7019_1_147 e) (ec99905_7019_1_129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_201 ec99905_7019_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_360 e (ec99905_7019_1_129 e) (ec99905_7019_1_147 e) ec99905_7019_1_201 ec99905_7019_1_200 (ec99905_7019_1_401 e)

private theorem ec99905_7019_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_83 (ec99905_7019_1_147 e) (ec99905_7019_1_318 e) (ec99905_7019_1_400 e)

private theorem ec99905_7019_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_83 (ec99905_7019_1_318 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_83 (ec99905_7019_1_147 e) (ec99905_7019_1_318 e) (ec99905_7019_1_400 e)

private theorem ec99905_7019_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_147 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_83) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_83 (ec99905_7019_1_147 e) (ec99905_7019_1_318 e) (ec99905_7019_1_400 e)

private theorem ec99905_7019_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_220 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec99905_7019_1_188 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_214 ec99905_7019_1_237) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_382 e (ec99905_7019_1_362 e (ec99905_7019_1_188 e) ec99905_7019_1_230 (nat_lit 101) (ec99905_7019_1_355 e ec99905_7019_1_154 (ec99905_7019_1_188 e) (ec99905_7019_1_348 e) (ec99905_7019_1_373 e)))

private theorem ec99905_7019_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_214 ec99905_7019_1_237) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_408 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_7019_1_184 e) ec99905_7019_1_23 ((by decide +kernel))).2.2.1

private theorem ec99905_7019_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_51 e) ec99905_7019_1_228 → @LE.le Real Real.instLE (ec99905_7019_1_147 e) (ec99905_7019_1_51 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_199 ec99905_7019_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_359 e (ec99905_7019_1_147 e) (ec99905_7019_1_51 e) ec99905_7019_1_199 ec99905_7019_1_228 (ec99905_7019_1_405 e)

private theorem ec99905_7019_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_61 (ec99905_7019_1_274 e) (ec99905_7019_1_281 e) (ec99905_7019_1_406 e)

private theorem ec99905_7019_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_61 (ec99905_7019_1_281 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_61 (ec99905_7019_1_274 e) (ec99905_7019_1_281 e) (ec99905_7019_1_406 e)

private theorem ec99905_7019_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_274 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_61 (ec99905_7019_1_274 e) (ec99905_7019_1_281 e) (ec99905_7019_1_406 e)

private theorem ec99905_7019_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_286) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_286 Bool.false (nat_lit 6553599) (ec99905_7019_1_409 e)

private theorem ec99905_7019_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_145 e) (ec99905_7019_1_71 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_226 ec99905_7019_1_218) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_360 e (ec99905_7019_1_71 e) (ec99905_7019_1_145 e) ec99905_7019_1_226 ec99905_7019_1_218 (ec99905_7019_1_364 e (ec99905_7019_1_50 e) ec99905_7019_1_222 (nat_lit 1000) (ec99905_7019_1_353 e ec99905_7019_1_146 (ec99905_7019_1_50 e) (ec99905_7019_1_346 e) (ec99905_7019_1_376 e))) (ec99905_7019_1_355 e ec99905_7019_1_131 (ec99905_7019_1_145 e) (ec99905_7019_1_341 e) (ec99905_7019_1_377 e))

private theorem ec99905_7019_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_226 ec99905_7019_1_218) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_415 e (ec99905_7019_1_112 e)

private theorem ec99905_7019_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_37 (ec99905_7019_1_249 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_37 ec99905_7019_1_124 (ec99905_7019_1_249 e) (ec99905_7019_1_412 e)

private theorem ec99905_7019_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) ec99905_7019_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_37 ec99905_7019_1_124 (ec99905_7019_1_249 e) (ec99905_7019_1_412 e)

private theorem ec99905_7019_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_7019_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_37) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_37 ec99905_7019_1_124 (ec99905_7019_1_249 e) (ec99905_7019_1_412 e)

private theorem ec99905_7019_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) ec99905_7019_1_130 ec99905_7019_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) (Nat.add ec99905_7019_1_191 ec99905_7019_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_366 e (ec99905_7019_1_274 e) ec99905_7019_1_130 ec99905_7019_1_191 ec99905_7019_1_192 (ec99905_7019_1_411 e)

private theorem ec99905_7019_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) ec99905_7019_1_259 → @Eq Real (ec99905_7019_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_190 ec99905_7019_1_259) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) ec99905_7019_1_190 ec99905_7019_1_259 (ec99905_7019_1_413 e)

private theorem ec99905_7019_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 19857407)) ec99905_7019_1_285) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_285 Bool.false (nat_lit 19857407) (ec99905_7019_1_416 e)

private theorem ec99905_7019_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_7019_1_124) (Nat.mul (nat_lit 1) ec99905_7019_1_186) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_362 e ec99905_7019_1_124 ec99905_7019_1_186 (nat_lit 1) (ec99905_7019_1_418 e)

private theorem ec99905_7019_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_7019_1_124)) (Nat.mul (nat_lit 100) ec99905_7019_1_185) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_364 e ec99905_7019_1_124 ec99905_7019_1_185 (nat_lit 100) (ec99905_7019_1_419 e)

private theorem ec99905_7019_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_142 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_24 (ec99905_7019_1_142 e) (ec99905_7019_1_207 e) (ec99905_7019_1_417 e)

private theorem ec99905_7019_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_24 (ec99905_7019_1_142 e) (ec99905_7019_1_207 e) (ec99905_7019_1_417 e)

private theorem ec99905_7019_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_24 (ec99905_7019_1_207 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_24 (ec99905_7019_1_142 e) (ec99905_7019_1_207 e) (ec99905_7019_1_417 e)

private theorem ec99905_7019_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) ec99905_7019_1_8 ec99905_7019_1_74 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_356 e ec99905_7019_1_8 (ec99905_7019_1_170 e) ec99905_7019_1_74 (ec99905_7019_1_427 e)

private theorem ec99905_7019_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (ec99905_7019_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 ec99905_7019_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e ec99905_7019_1_8 (ec99905_7019_1_170 e) ec99905_7019_1_74 (ec99905_7019_1_427 e)

private theorem ec99905_7019_1_430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_7019_1_170 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 ec99905_7019_1_8) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e ec99905_7019_1_8 (ec99905_7019_1_170 e) ec99905_7019_1_74 (ec99905_7019_1_427 e)

private theorem ec99905_7019_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) ec99905_7019_1_45 ec99905_7019_1_176 → @LT.lt Real Real.instLT ec99905_7019_1_132 ec99905_7019_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_189 ec99905_7019_1_176) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_358 e ec99905_7019_1_132 ec99905_7019_1_45 ec99905_7019_1_189 ec99905_7019_1_176 (ec99905_7019_1_424 e)

private theorem ec99905_7019_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_21 e) ec99905_7019_1_212 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) (Nat.add ec99905_7019_1_182 ec99905_7019_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_366 e (ec99905_7019_1_142 e) (ec99905_7019_1_21 e) ec99905_7019_1_182 ec99905_7019_1_212 (ec99905_7019_1_426 e)

private theorem ec99905_7019_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_51 e)) ec99905_7019_1_232 → @Eq Real (ec99905_7019_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_51 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_181 ec99905_7019_1_232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_51 e)) ec99905_7019_1_181 ec99905_7019_1_232 (ec99905_7019_1_425 e)

private theorem ec99905_7019_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_144 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec99905_7019_1_51 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_229 ec99905_7019_1_206) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_360 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec99905_7019_1_51 e)) (ec99905_7019_1_144 e) ec99905_7019_1_229 ec99905_7019_1_206 (ec99905_7019_1_364 e (ec99905_7019_1_51 e) ec99905_7019_1_225 (nat_lit 20) (ec99905_7019_1_353 e ec99905_7019_1_150 (ec99905_7019_1_51 e) (ec99905_7019_1_347 e) (ec99905_7019_1_374 e))) (ec99905_7019_1_393 e)

private theorem ec99905_7019_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_229 ec99905_7019_1_206) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_434 e (ec99905_7019_1_107 e).2.1

private theorem ec99905_7019_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_7019_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_7019_1_164 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_353 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835680921004699472739696640)) (ec99905_7019_1_428 e)

private theorem ec99905_7019_1_437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e)) ec99905_7019_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_7019_1_164 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_355 e (nat_lit 1) ec99905_7019_1_32 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835680921004699472739696640)) (ec99905_7019_1_428 e)

private theorem ec99905_7019_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) ec99905_7019_1_257 → @Eq Real (ec99905_7019_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_178 ec99905_7019_1_257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_365 e (ec99905_7019_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) ec99905_7019_1_178 ec99905_7019_1_257 (ec99905_7019_1_430 e)

private theorem ec99905_7019_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_282) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_282 Bool.false (nat_lit 6553599) (ec99905_7019_1_435 e)

private theorem ec99905_7019_1_440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_7019_1_32)) (Nat.mul (nat_lit 18446744073709551616) ec99905_7019_1_171) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_364 e ec99905_7019_1_32 ec99905_7019_1_171 (nat_lit 18446744073709551616) (ec99905_7019_1_436 e)

private theorem ec99905_7019_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_7019_1_32) (Nat.mul (nat_lit 1048576) ec99905_7019_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_367 e (nat_lit 1048576) (ec99905_7019_1_437 e)

private theorem ec99905_7019_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_7019_1_32) (Nat.mul (nat_lit 70) ec99905_7019_1_169) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_367 e (nat_lit 70) (ec99905_7019_1_437 e)

private theorem ec99905_7019_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_284 ec99905_7019_1_295) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_284 ec99905_7019_1_295 Bool.false Bool.false (ec99905_7019_1_439 e)

private theorem ec99905_7019_1_444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add (nat_lit 0) ec99905_7019_1_169) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_358 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_7019_1_32 (nat_lit 0) ec99905_7019_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_7019_1_354 e)) (ec99905_7019_1_437 e)

private theorem ec99905_7019_1_445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add (nat_lit 0) ec99905_7019_1_169) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_444 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_7019_1_446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_129 e) ec99905_7019_1_202 → @LT.lt Real Real.instLT ec99905_7019_1_58 (ec99905_7019_1_129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_179 ec99905_7019_1_202) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_358 e ec99905_7019_1_58 (ec99905_7019_1_129 e) ec99905_7019_1_179 ec99905_7019_1_202 (ec99905_7019_1_440 e)

private theorem ec99905_7019_1_447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_7019_1_147 e) (ec99905_7019_1_51 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_199 ec99905_7019_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_410 e (ec99905_7019_1_375 e)

private theorem ec99905_7019_1_448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_199 ec99905_7019_1_228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_447 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_7019_1_137 e) (ec99905_7019_1_31 e) (ec99905_7019_1_14 e ec_h0) (ec99905_7019_1_139 e))

private theorem ec99905_7019_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_301 ec99905_7019_1_298) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_380 e (ec99905_7019_1_394 e)

private theorem ec99905_7019_1_450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 1208920230251174840389730303)) ec99905_7019_1_175) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_175 Bool.true (nat_lit 1208920230251174840389730303) (ec99905_7019_1_445 e)

private theorem ec99905_7019_1_451 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_7019_1_279) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_361 e ec99905_7019_1_279 Bool.false (nat_lit 65535999) (ec99905_7019_1_448 e ec_h0)

private theorem ec99905_7019_1_452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e))) (Nat.add ec99905_7019_1_205 ec99905_7019_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_395 e (ec99905_7019_1_383 e)

private theorem ec99905_7019_1_453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (ec99905_7019_1_172 e) ec99905_7019_1_204 → @Eq Real (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_277 ec99905_7019_1_204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_360 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e)) (ec99905_7019_1_172 e) ec99905_7019_1_277 ec99905_7019_1_204 (ec99905_7019_1_452 e)

private theorem ec99905_7019_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_142 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_7019_1_51 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_181 ec99905_7019_1_232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_433 e (ec99905_7019_1_362 e (ec99905_7019_1_51 e) ec99905_7019_1_228 (nat_lit 10) (ec99905_7019_1_375 e))

private theorem ec99905_7019_1_455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_181 ec99905_7019_1_232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_454 e (ec99905_7019_1_105 e).2.1

private theorem ec99905_7019_1_456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_276) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_276 Bool.false (nat_lit 6553599) (ec99905_7019_1_455 e)

private theorem ec99905_7019_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_280 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_278 ec99905_7019_1_280) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_278 ec99905_7019_1_280 Bool.false Bool.false (ec99905_7019_1_456 e)

private theorem ec99905_7019_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) (Nat.add ec99905_7019_1_213 ec99905_7019_1_173) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_381 e (ec99905_7019_1_429 e)

private theorem ec99905_7019_1_459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) (Nat.add ec99905_7019_1_182 ec99905_7019_1_212) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_432 e (ec99905_7019_1_385 e)

private theorem ec99905_7019_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_147 e) (ec99905_7019_1_129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_201 ec99905_7019_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_404 e (ec99905_7019_1_407 e)

private theorem ec99905_7019_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_201 ec99905_7019_1_200) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_460 e (ec99905_7019_1_136 e).2

private theorem ec99905_7019_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_7019_1_258) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_258 Bool.false (nat_lit 65535999) (ec99905_7019_1_461 e)

private theorem ec99905_7019_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_260 ec99905_7019_1_287) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_260 ec99905_7019_1_287 Bool.false Bool.false (ec99905_7019_1_462 e)

private theorem ec99905_7019_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) (Nat.add ec99905_7019_1_191 ec99905_7019_1_192) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_420 e (ec99905_7019_1_423 e)

private theorem ec99905_7019_1_465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_7019_1_58 (ec99905_7019_1_129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_179 ec99905_7019_1_202) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_446 e (ec99905_7019_1_402 e)

private theorem ec99905_7019_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_7019_1_354 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_129 e) ec99905_7019_1_57) (Nat.add ec99905_7019_1_202 ec99905_7019_1_174) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_403 e (ec99905_7019_1_441 e)

private theorem ec99905_7019_1_467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_284 ec99905_7019_1_295) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_443 e (ec99905_7019_1_414 e)

private theorem ec99905_7019_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_144 e) (ec99905_7019_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_277 ec99905_7019_1_204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_453 e (ec99905_7019_1_398 e)

private theorem ec99905_7019_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_277 ec99905_7019_1_204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_468 e ((ec99905_7019_1_155 e).2.2.2.2.2.2.1 (ec99905_7019_1_288 e ec_h0))

private theorem ec99905_7019_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_322 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_320 ec99905_7019_1_322) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_320 ec99905_7019_1_322 Bool.false Bool.false (ec99905_7019_1_467 e)

private theorem ec99905_7019_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_312) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_361 e ec99905_7019_1_312 Bool.false (nat_lit 6553599) (ec99905_7019_1_469 e ec_h0)

private theorem ec99905_7019_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_7019_1_132 ec99905_7019_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_189 ec99905_7019_1_176) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_431 e (ec99905_7019_1_442 e)

private theorem ec99905_7019_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_189 ec99905_7019_1_176) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_472 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_7019_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_7019_1_248) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_248 Bool.true (nat_lit 65535) (ec99905_7019_1_473 e)

private theorem ec99905_7019_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_183 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_250 ec99905_7019_1_183) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_250 ec99905_7019_1_183 Bool.true Bool.true (ec99905_7019_1_474 e)

private theorem ec99905_7019_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_7019_1_145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_129 e) ec99905_7019_1_57) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_219 ec99905_7019_1_251) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_358 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_7019_1_145 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_129 e) ec99905_7019_1_57) ec99905_7019_1_219 ec99905_7019_1_251 (ec99905_7019_1_364 e (ec99905_7019_1_145 e) ec99905_7019_1_217 (nat_lit 65536) (ec99905_7019_1_353 e ec99905_7019_1_131 (ec99905_7019_1_145 e) (ec99905_7019_1_341 e) (ec99905_7019_1_377 e))) (ec99905_7019_1_466 e)

private theorem ec99905_7019_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_219 ec99905_7019_1_251) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_476 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_7019_1_129 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_7019_1_30 e) ec99905_7019_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec99905_7019_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 302)) ec99905_7019_1_310) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_361 e ec99905_7019_1_310 Bool.true (nat_lit 302) (ec99905_7019_1_477 e)

private theorem ec99905_7019_1_479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_274 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_220 e) (ec99905_7019_1_170 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_190 ec99905_7019_1_259) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_421 e (ec99905_7019_1_458 e)

private theorem ec99905_7019_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_179 ec99905_7019_1_202) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_465 e (ec99905_7019_1_390 e ec_h0)

private theorem ec99905_7019_1_481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_311 ec99905_7019_1_313) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_311 ec99905_7019_1_313 Bool.true Bool.false (ec99905_7019_1_478 e)

private theorem ec99905_7019_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 65535696)) ec99905_7019_1_252) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_361 e ec99905_7019_1_252 Bool.true (nat_lit 65535696) (ec99905_7019_1_480 e ec_h0)

private theorem ec99905_7019_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_255 ec99905_7019_1_309) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_363 e ec99905_7019_1_255 ec99905_7019_1_309 Bool.true Bool.false (ec99905_7019_1_482 e ec_h0)

private theorem ec99905_7019_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_7019_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_274 e) ec99905_7019_1_130) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_203 ec99905_7019_1_254) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_399 e (ec99905_7019_1_464 e)

private theorem ec99905_7019_1_485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_7019_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_7019_1_142 e) (ec99905_7019_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_178 ec99905_7019_1_257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_438 e (ec99905_7019_1_459 e)

private theorem ec99905_7019_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_278 ec99905_7019_1_280) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_457 e (ec99905_7019_1_451 e ec_h0)

private theorem ec99905_7019_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_178 ec99905_7019_1_257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_485 e ((ec99905_7019_1_156 e).2.2.2.2.2.2.1 (ec99905_7019_1_289 e ec_h0))

private theorem ec99905_7019_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_260 ec99905_7019_1_287) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_463 e (ec99905_7019_1_422 e)

private theorem ec99905_7019_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.mul (Nat.succ (nat_lit 6553599)) ec99905_7019_1_299) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_361 e ec99905_7019_1_299 Bool.false (nat_lit 6553599) (ec99905_7019_1_487 e ec_h0)

private theorem ec99905_7019_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_333 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_316 ec99905_7019_1_333) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_363 e ec99905_7019_1_316 ec99905_7019_1_333 Bool.false Bool.true (ec99905_7019_1_486 e ec_h0)

private theorem ec99905_7019_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_302 ec99905_7019_1_307) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_363 e ec99905_7019_1_302 ec99905_7019_1_307 Bool.false Bool.false (ec99905_7019_1_489 e ec_h0)

private theorem ec99905_7019_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_320 ec99905_7019_1_322) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_470 e (ec99905_7019_1_449 e)

private theorem ec99905_7019_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_250 ec99905_7019_1_183) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_475 e (ec99905_7019_1_450 e)

private theorem ec99905_7019_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_296 ec99905_7019_1_317) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_296 ec99905_7019_1_317 Bool.true Bool.false (ec99905_7019_1_493 e)

private theorem ec99905_7019_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_311 ec99905_7019_1_313) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_481 e (ec99905_7019_1_471 e ec_h0)

private theorem ec99905_7019_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_296 ec99905_7019_1_317) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_494 e (ec99905_7019_1_488 e)

private theorem ec99905_7019_1_497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_334 ec99905_7019_1_343) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_334 ec99905_7019_1_343 Bool.true Bool.false (ec99905_7019_1_496 e)

private theorem ec99905_7019_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_316 ec99905_7019_1_333) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_490 e ec_h0 (ec99905_7019_1_495 e ec_h0)

private theorem ec99905_7019_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_342 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_344 ec99905_7019_1_342) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_363 e ec99905_7019_1_344 ec99905_7019_1_342 Bool.true Bool.true (ec99905_7019_1_498 e ec_h0)

private theorem ec99905_7019_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_334 ec99905_7019_1_343) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_497 e (ec99905_7019_1_492 e)

private theorem ec99905_7019_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) ec99905_7019_1_370 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_354 e) (Nat.add ec99905_7019_1_368 ec99905_7019_1_370) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_7019_1_363 e ec99905_7019_1_368 ec99905_7019_1_370 Bool.true Bool.true (ec99905_7019_1_500 e)

private theorem ec99905_7019_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_7019_1_292 e) (Nat.add (nat_lit 0) ec99905_7019_1_60) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_7019_1_351 e ec_h0

private theorem ec99905_7019_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e)) → @LT.lt Real Real.instLT (ec99905_7019_1_162 e) (ec99905_7019_1_304 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_7019_1_304 e) (ec99905_7019_1_162 e) h

private theorem ec99905_7019_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 4835680921004699472739696640) ec99905_7019_1_164 (ec99905_7019_1_352 e) (Nat.add ec99905_7019_1_368 ec99905_7019_1_370) (ec99905_7019_1_501 e (ec99905_7019_1_499 e ec_h0 (ec99905_7019_1_363 e ec99905_7019_1_323 ec99905_7019_1_319 Bool.false Bool.true (ec99905_7019_1_491 e ec_h0 (ec99905_7019_1_361 e ec99905_7019_1_306 Bool.false (nat_lit 6553599) (ec99905_7019_1_479 e ((ec99905_7019_1_256 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_7019_1_256 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_7019_1_216 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_216 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_7019_1_304 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_216 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_246 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_7019_1_304 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_7019_1_223 e (ec99905_7019_1_246 e)).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec99905_7019_1_20 (ec99905_7019_1_283 e) (ec99905_7019_1_86 ec99905_7019_1_180) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_246 e) (nat_lit 0) (ec99905_7019_1_28 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_7019_1_292 e)) (ec99905_7019_1_291 e (nat_lit 1) (ec99905_7019_1_246 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_7019_1_336 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_7019_1_303 e ec99905_7019_1_180 Bool.false Bool.false (ec99905_7019_1_502 e ec_h0) (ec99905_7019_1_303 e ec99905_7019_1_148 Bool.false Bool.false (ec99905_7019_1_502 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_7019_1_292 e) (ec99905_7019_1_245 e) (ec99905_7019_1_246 e) ec99905_7019_1_116 ec99905_7019_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_7019_1_292 e) (ec99905_7019_1_163 e) (ec99905_7019_1_163 e) ec99905_7019_1_66 ec99905_7019_1_66 (ec99905_7019_1_337 e) (ec99905_7019_1_337 e)) (ec99905_7019_1_290 e (nat_lit 1) (ec99905_7019_1_246 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_7019_1_336 e)) (ec99905_7019_1_243 e)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_7019_1_162 e) (ec99905_7019_1_304 e) ((ec99905_7019_1_155 e).1 (ec99905_7019_1_42 e ec99905_7019_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 10))).1 (ec99905_7019_1_123 e ec_h0)) (ec99905_7019_1_503 e h)))) (ec99905_7019_1_289 e ec_h0)))))) (ec99905_7019_1_483 e ec_h0 (ec99905_7019_1_361 e ec99905_7019_1_305 Bool.false (nat_lit 6553599) (ec99905_7019_1_484 e (ec99905_7019_1_19 (nat_lit 1) (ec99905_7019_1_162 e) (ec99905_7019_1_261 e) (ec99905_7019_1_288 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec99905_7019_1_38 (ec99905_7019_1_325 e) (Nat.add ec99905_7019_1_143 ec99905_7019_1_161) (ec99905_7019_1_162 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_7019_1_261 e)) (ec99905_7019_1_53 ec99905_7019_1_5) (Nat.mul (nat_lit 2) ec99905_7019_1_59) (ec99905_7019_1_328 e ec99905_7019_1_5 (ec99905_7019_1_162 e) (ec99905_7019_1_275 e) (ec99905_7019_1_369 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_7019_1_327 e) (ec99905_7019_1_261 e) ec99905_7019_1_59 (nat_lit 2) (ec99905_7019_1_331 e (nat_lit 1) (ec99905_7019_1_261 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_7019_1_371 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_7019_1_327 e) ec99905_7019_1_143 ec99905_7019_1_161 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_7019_1_327 e) (ec99905_7019_1_162 e) (ec99905_7019_1_304 e) ec99905_7019_1_80 ec99905_7019_1_89 (ec99905_7019_1_331 e ec99905_7019_1_5 (ec99905_7019_1_162 e) (ec99905_7019_1_275 e) (ec99905_7019_1_369 e)) (ec99905_7019_1_328 e ec99905_7019_1_22 (ec99905_7019_1_304 e) (ec99905_7019_1_308 e) (ec99905_7019_1_329 e)) (ec99905_7019_1_503 e h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_7019_1_327 e) (ec99905_7019_1_304 e) (ec99905_7019_1_315 e) ec99905_7019_1_96 ec99905_7019_1_118 (ec99905_7019_1_331 e ec99905_7019_1_22 (ec99905_7019_1_304 e) (ec99905_7019_1_308 e) (ec99905_7019_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_7019_1_327 e) (ec99905_7019_1_261 e) (ec99905_7019_1_261 e) ec99905_7019_1_68 ec99905_7019_1_68 (ec99905_7019_1_372 e) (ec99905_7019_1_372 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_7019_1_216 e) (ec99905_7019_1_246 e) (ec99905_7019_1_245 e) (ec99905_7019_1_304 e) (ec99905_7019_1_315 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_7019_1_304 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_7019_1_216 e) (ec99905_7019_1_163 e) (ec99905_7019_1_163 e) (ec99905_7019_1_261 e) (ec99905_7019_1_261 e) (ec99905_7019_1_270 e) (ec99905_7019_1_270 e)) (ec99905_7019_1_243 e)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma threshold_le :
    e.setup.threshold e.quota ≤ (e.k:ℝ)^20*e.ℓ := by
  change (((e.s:ℝ)^3)^10)^101 * (e.quota + e.quota) ≤ _
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_7019_1_304 e) (ec99905_7019_1_162 e)) (ec99905_7019_1_504 e ec_h0)))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}

private theorem ec12990_2713_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec12990_2713_1_22 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_14 e ec_h0).1

private theorem ec12990_2713_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_14 e ec_h0).2

private theorem ec12990_2713_1_26 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_23 e ec_h0).1

private theorem ec12990_2713_1_27 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_23 e ec_h0).2

private theorem ec12990_2713_1_34 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec12990_2713_1_70 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_2713_1_49 e)

private theorem ec12990_2713_1_83 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec12990_2713_1_73 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec12990_2713_1_73 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec12990_2713_1_73

private theorem ec12990_2713_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_20 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (ec12990_2713_1_20 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec12990_2713_1_27 e ec_h0)

private theorem ec12990_2713_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_52 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_52 e) ec12990_2713_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_52 e) ec12990_2713_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_52 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_52 e) → @LE.le Real Real.instLE (ec12990_2713_1_52 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_52 e) ec12990_2713_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_2713_1_52 e) ec12990_2713_1_35 ((by decide +kernel))).2

private theorem ec12990_2713_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_70 e ec12990_2713_1_36 ((by decide +kernel))).2

private theorem ec12990_2713_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_70 e ec12990_2713_1_35 ((by decide +kernel))).2

private theorem ec12990_2713_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_146 e).2.1

private theorem ec12990_2713_1_168 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_2713_1_158)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_2713_1_158)) ec12990_2713_1_158) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec12990_2713_1_158

private theorem ec12990_2713_1_169 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_2713_1_158) :=
  ec12990_2713_1_168.1

private theorem ec12990_2713_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2713_1_179 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_2713_1_179 e))) (ec12990_2713_1_179 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec12990_2713_1_179 e)

private theorem ec12990_2713_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_2713_1_179 e))) (ec12990_2713_1_179 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_192 e).2

private theorem ec12990_2713_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2713_1_179 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_192 e).1

private theorem ec12990_2713_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)

private theorem ec12990_2713_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_183 e) → @LE.le Real Real.instLE (ec12990_2713_1_183 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_183 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_183 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_183 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_2713_1_183 e) (ec12990_2713_1_20 e)

private theorem ec12990_2713_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_213 e).2.2.2.2

private theorem ec12990_2713_1_309 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266

private theorem ec12990_2713_1_310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 ec12990_2713_1_39 ec12990_2713_1_266 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266

private theorem ec12990_2713_1_311 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_39 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266

private theorem ec12990_2713_1_323 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2713_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2713_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec12990_2713_1_312

private theorem ec12990_2713_1_324 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2713_1_312 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2713_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec12990_2713_1_312

private theorem ec12990_2713_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_194 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_2713_1_194 e) (ec12990_2713_1_49 e) (ec12990_2713_1_26 e ec_h0) (ec12990_2713_1_197 e)

private theorem ec12990_2713_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_49 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_194 e) (ec12990_2713_1_49 e) (ec12990_2713_1_197 e) (ec12990_2713_1_26 e ec_h0)

private theorem ec12990_2713_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) ec12990_2713_1_59 (ec12990_2713_1_357 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

private theorem ec12990_2713_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

private theorem ec12990_2713_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

private theorem ec12990_2713_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e)

private theorem ec12990_2713_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_2713_1_391 e)

private theorem ec12990_2713_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)

private theorem ec12990_2713_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) ec12990_2713_1_33 (ec12990_2713_1_422 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)

private theorem ec12990_2713_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e)

private theorem ec12990_2713_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_84 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

private theorem ec12990_2713_1_450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_84 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

private theorem ec12990_2713_1_453 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) ec12990_2713_1_84 (ec12990_2713_1_439 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

private theorem ec12990_2713_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)

private theorem ec12990_2713_1_456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_455 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_455 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_2713_1_455 e)

private theorem ec12990_2713_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_213 e).1 ((ec12990_2713_1_146 e).1 (ec12990_2713_1_367 e ec_h0)) (ec12990_2713_1_141 e ec_h0)

private theorem ec12990_2713_1_506 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 ec12990_2713_1_18 ec12990_2713_1_113 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 ec12990_2713_1_18 ec12990_2713_1_170 ec12990_2713_1_113 ec12990_2713_1_310

private theorem ec12990_2713_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_227 e).2.2.2.2.2.2.1 (ec12990_2713_1_504 e ec_h0)

private theorem ec12990_2713_1_551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) ec12990_2713_1_29 (ec12990_2713_1_290 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_387 e ec12990_2713_1_29 (ec12990_2713_1_76 e) (ec12990_2713_1_290 e) (ec12990_2713_1_383 e)

private theorem ec12990_2713_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) ec12990_2713_1_10 (ec12990_2713_1_292 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) ec12990_2713_1_10 (ec12990_2713_1_244 e) (ec12990_2713_1_292 e) (ec12990_2713_1_436 e)

private theorem ec12990_2713_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) ec12990_2713_1_63 ec12990_2713_1_343 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_454 e ec12990_2713_1_63 (ec12990_2713_1_205 e) ec12990_2713_1_343 (ec12990_2713_1_453 e)

private theorem ec12990_2713_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) ec12990_2713_1_8 ec12990_2713_1_103 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_387 e ec12990_2713_1_8 (ec12990_2713_1_205 e) ec12990_2713_1_103 (ec12990_2713_1_551 e)

private theorem ec12990_2713_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2713_1_180 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

private theorem ec12990_2713_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

private theorem ec12990_2713_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7231123676894144234659600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7231123676894144234659600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7231123676894144234659600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_180 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

private theorem ec12990_2713_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_180 (ec12990_2713_1_607 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)

private theorem ec12990_2713_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_2713_1_609 e)

private theorem ec12990_2713_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) ec12990_2713_1_37 ec12990_2713_1_193 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_454 e ec12990_2713_1_37 ec12990_2713_1_170 ec12990_2713_1_193 (ec12990_2713_1_573 e)

private theorem ec12990_2713_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) ec12990_2713_1_19 ec12990_2713_1_110 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_454 e ec12990_2713_1_19 ec12990_2713_1_69 ec12990_2713_1_110 (ec12990_2713_1_624 e)

private theorem ec12990_2713_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e)) ec12990_2713_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_84 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_449 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_2713_1_634 e)

private theorem ec12990_2713_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_174 (ec12990_2713_1_599 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_174 (ec12990_2713_1_251 e) (ec12990_2713_1_599 e) (ec12990_2713_1_613 e)

private theorem ec12990_2713_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)) (ec12990_2713_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_180 ec12990_2713_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_612 e ec12990_2713_1_162 (ec12990_2713_1_67 e) (ec12990_2713_1_589 e) (ec12990_2713_1_688 e)

private theorem ec12990_2713_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_162 (ec12990_2713_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_162 (ec12990_2713_1_67 e) (ec12990_2713_1_589 e) (ec12990_2713_1_688 e)

private theorem ec12990_2713_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_151 (ec12990_2713_1_572 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_151 (ec12990_2713_1_179 e) (ec12990_2713_1_572 e) (ec12990_2713_1_694 e)

private theorem ec12990_2713_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_140 (ec12990_2713_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_140 (ec12990_2713_1_207 e) (ec12990_2713_1_560 e) (ec12990_2713_1_697 e)

private theorem ec12990_2713_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_122 (ec12990_2713_1_549 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_122 ec12990_2713_1_170 (ec12990_2713_1_549 e) (ec12990_2713_1_699 e)

private theorem ec12990_2713_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_108 (ec12990_2713_1_540 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_108 (ec12990_2713_1_43 e) (ec12990_2713_1_540 e) (ec12990_2713_1_702 e)

private theorem ec12990_2713_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_88 (ec12990_2713_1_496 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_88 (ec12990_2713_1_271 e) (ec12990_2713_1_496 e) (ec12990_2713_1_703 e)

private theorem ec12990_2713_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_65 (ec12990_2713_1_428 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_65 (ec12990_2713_1_201 e) (ec12990_2713_1_428 e) (ec12990_2713_1_706 e)

private theorem ec12990_2713_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_44 (ec12990_2713_1_294 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_44 (ec12990_2713_1_254 e) (ec12990_2713_1_294 e) (ec12990_2713_1_707 e)

private theorem ec12990_2713_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e)) ec12990_2713_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2713_1_180 ec12990_2713_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_612 e ec12990_2713_1_2 ec12990_2713_1_45 (ec12990_2713_1_226 e) (ec12990_2713_1_709 e)

private theorem ec12990_2713_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) ec12990_2713_1_2 (ec12990_2713_1_226 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_611 e ec12990_2713_1_2 ec12990_2713_1_45 (ec12990_2713_1_226 e) (ec12990_2713_1_709 e)

private theorem ec12990_2713_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_203 e) (ec12990_2713_1_98 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_322 ec12990_2713_1_202) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_620 e (ec12990_2713_1_98 e) (ec12990_2713_1_203 e) ec12990_2713_1_322 ec12990_2713_1_202 (ec12990_2713_1_615 e (ec12990_2713_1_67 e) ec12990_2713_1_298 (nat_lit 1000) (ec12990_2713_1_610 e ec12990_2713_1_162 (ec12990_2713_1_67 e) (ec12990_2713_1_589 e) (ec12990_2713_1_688 e))) (ec12990_2713_1_612 e (nat_lit 1) (ec12990_2713_1_203 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7231123676894144234659600)) (ec12990_2713_1_712 e))

private theorem ec12990_2713_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_322 ec12990_2713_1_202) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_717 e (ec12990_2713_1_155 e)

private theorem ec12990_2713_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_271 e) ec12990_2713_1_190) (Nat.add ec12990_2713_1_239 ec12990_2713_1_275) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_622 e (ec12990_2713_1_271 e) ec12990_2713_1_190 ec12990_2713_1_239 ec12990_2713_1_275 (ec12990_2713_1_612 e ec12990_2713_1_88 (ec12990_2713_1_271 e) (ec12990_2713_1_496 e) (ec12990_2713_1_703 e)) (ec12990_2713_1_618 e ec12990_2713_1_170 ec12990_2713_1_263 (nat_lit 3) (ec12990_2713_1_612 e ec12990_2713_1_122 ec12990_2713_1_170 (ec12990_2713_1_549 e) (ec12990_2713_1_699 e)))

private theorem ec12990_2713_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_2713_1_75 (ec12990_2713_1_179 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_224 ec12990_2713_1_287) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_619 e ec12990_2713_1_75 (ec12990_2713_1_179 e) ec12990_2713_1_224 ec12990_2713_1_287 (ec12990_2713_1_615 e ec12990_2713_1_45 ec12990_2713_1_210 (nat_lit 18446744073709551616) (ec12990_2713_1_610 e ec12990_2713_1_2 ec12990_2713_1_45 (ec12990_2713_1_226 e) (ec12990_2713_1_709 e))) (ec12990_2713_1_612 e ec12990_2713_1_151 (ec12990_2713_1_179 e) (ec12990_2713_1_572 e) (ec12990_2713_1_694 e))

private theorem ec12990_2713_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_614 e ec12990_2713_1_403 Bool.false (nat_lit 99) (ec12990_2713_1_718 e)

private theorem ec12990_2713_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_201 e) (ec12990_2713_1_43 e)) (Nat.add ec12990_2713_1_228 ec12990_2713_1_253) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_622 e (ec12990_2713_1_201 e) (ec12990_2713_1_43 e) ec12990_2713_1_228 ec12990_2713_1_253 (ec12990_2713_1_612 e ec12990_2713_1_65 (ec12990_2713_1_201 e) (ec12990_2713_1_428 e) (ec12990_2713_1_706 e)) (ec12990_2713_1_612 e ec12990_2713_1_108 (ec12990_2713_1_43 e) (ec12990_2713_1_540 e) (ec12990_2713_1_702 e))

private theorem ec12990_2713_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_2713_1_235 (ec12990_2713_1_205 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec12990_2713_1_84 (ec12990_2713_1_439 e) (Nat.add ec12990_2713_1_344 ec12990_2713_1_336) ec12990_2713_1_235 (ec12990_2713_1_205 e) (Nat.add ec12990_2713_1_125 ec12990_2713_1_149) (ec12990_2713_1_99 ec12990_2713_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_2713_1_455 e) ec12990_2713_1_69 ec12990_2713_1_185 ec12990_2713_1_125 ec12990_2713_1_149 (ec12990_2713_1_449 e ec12990_2713_1_19 ec12990_2713_1_69 ec12990_2713_1_110 (ec12990_2713_1_624 e)) (ec12990_2713_1_461 e ec12990_2713_1_170 ec12990_2713_1_137 (nat_lit 64) (ec12990_2713_1_449 e ec12990_2713_1_37 ec12990_2713_1_170 ec12990_2713_1_193 (ec12990_2713_1_573 e)))) (ec12990_2713_1_450 e ec12990_2713_1_63 (ec12990_2713_1_205 e) ec12990_2713_1_343 (ec12990_2713_1_453 e)) (nat_lit 9) ((by decide +kernel)) (ec12990_2713_1_456 e ec12990_2713_1_344 ec12990_2713_1_336 Bool.true Bool.true (ec12990_2713_1_456 e ec12990_2713_1_156 ec12990_2713_1_250 Bool.false Bool.true (ec12990_2713_1_462 e ec12990_2713_1_134 Bool.false (nat_lit 9) (ec12990_2713_1_464 e ec12990_2713_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_119 (nat_lit 0) (ec12990_2713_1_450 e ec12990_2713_1_19 ec12990_2713_1_69 ec12990_2713_1_110 (ec12990_2713_1_624 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_2713_1_455 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec12990_2713_1_69 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec12990_2713_1_462 e ec12990_2713_1_230 Bool.true (nat_lit 63) (ec12990_2713_1_457 e ec12990_2713_1_182 ec12990_2713_1_77 ec12990_2713_1_152 ec12990_2713_1_124 (ec12990_2713_1_460 e ec12990_2713_1_170 ec12990_2713_1_131 (nat_lit 10) (ec12990_2713_1_450 e ec12990_2713_1_37 ec12990_2713_1_170 ec12990_2713_1_193 (ec12990_2713_1_573 e))) (ec12990_2713_1_461 e ec12990_2713_1_45 ec12990_2713_1_112 (nat_lit 7) (ec12990_2713_1_640 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec12990_2713_1_39 ec12990_2713_1_266 (Nat.add ec12990_2713_1_100 ec12990_2713_1_87) ec12990_2713_1_182 ec12990_2713_1_77 (Nat.mul (nat_lit 10) ec12990_2713_1_90) (Nat.mul (nat_lit 7) ec12990_2713_1_61) (ec12990_2713_1_324 ec12990_2713_1_170 ec12990_2713_1_90 (nat_lit 10) (ec12990_2713_1_311 ec12990_2713_1_18 ec12990_2713_1_170 ec12990_2713_1_113 ec12990_2713_1_310)) (ec12990_2713_1_323 ec12990_2713_1_45 ec12990_2713_1_61 (nat_lit 7) (ec12990_2713_1_309 (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_2713_1_506)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec12990_2713_1_312 ec12990_2713_1_181 ec12990_2713_1_68 ec12990_2713_1_100 ec12990_2713_1_87 (ec12990_2713_1_323 ec12990_2713_1_170 ec12990_2713_1_95 (nat_lit 100) (ec12990_2713_1_309 ec12990_2713_1_18 ec12990_2713_1_170 ec12990_2713_1_113 ec12990_2713_1_310)) (ec12990_2713_1_324 ec12990_2713_1_45 ec12990_2713_1_57 (nat_lit 70) (ec12990_2713_1_311 (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_2713_1_506)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec12990_2713_1_456 e ec12990_2713_1_249 ec12990_2713_1_142 Bool.false Bool.true (ec12990_2713_1_462 e ec12990_2713_1_234 Bool.false (nat_lit 9) (ec12990_2713_1_464 e ec12990_2713_1_74 (ec12990_2713_1_205 e) ec12990_2713_1_130 ec12990_2713_1_147 (ec12990_2713_1_460 e ec12990_2713_1_45 ec12990_2713_1_102 (nat_lit 100000) (ec12990_2713_1_450 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_2713_1_634 e))) (ec12990_2713_1_449 e ec12990_2713_1_63 (ec12990_2713_1_205 e) ec12990_2713_1_343 (ec12990_2713_1_453 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec12990_2713_1_59 (ec12990_2713_1_357 e) (Nat.add ec12990_2713_1_215 ec12990_2713_1_208) ec12990_2713_1_74 (ec12990_2713_1_205 e) (Nat.mul (nat_lit 100000) ec12990_2713_1_91) (ec12990_2713_1_71 ec12990_2713_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_2713_1_391 e) ec12990_2713_1_45 ec12990_2713_1_91 (nat_lit 100000) (ec12990_2713_1_392 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_2713_1_577 e))) (ec12990_2713_1_394 e ec12990_2713_1_8 (ec12990_2713_1_205 e) ec12990_2713_1_103 (ec12990_2713_1_551 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_2713_1_391 e) ec12990_2713_1_215 ec12990_2713_1_208 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_2713_1_391 e) ec12990_2713_1_198 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_2713_1_391 e) ec12990_2713_1_73 (ec12990_2713_1_76 e) ec12990_2713_1_109 ec12990_2713_1_121 (ec12990_2713_1_395 e ec12990_2713_1_45 ec12990_2713_1_89 (nat_lit 100) (ec12990_2713_1_394 e (nat_lit 1) ec12990_2713_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_2713_1_577 e))) (ec12990_2713_1_392 e ec12990_2713_1_29 (ec12990_2713_1_76 e) (ec12990_2713_1_290 e) (ec12990_2713_1_383 e)) (ec12990_2713_1_83 ec12990_2713_1_178 (ec12990_2713_1_76 e) (ec12990_2713_1_83 ec12990_2713_1_158 ec12990_2713_1_178 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_2713_1_158 ec12990_2713_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec12990_2713_1_158 ec12990_2713_1_45 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_2713_1_178 ec12990_2713_1_158 ec12990_2713_1_168.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_2713_1_167 (ec12990_2713_1_52 e) (ec12990_2713_1_22 e ec_h0) ec12990_2713_1_169)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_2713_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_2713_1_76 e)) (ec12990_2713_1_205 e) ec12990_2713_1_136 ec12990_2713_1_105 (ec12990_2713_1_395 e (ec12990_2713_1_76 e) ec12990_2713_1_123 (nat_lit 1000) (ec12990_2713_1_394 e ec12990_2713_1_29 (ec12990_2713_1_76 e) (ec12990_2713_1_290 e) (ec12990_2713_1_383 e))) (ec12990_2713_1_392 e ec12990_2713_1_8 (ec12990_2713_1_205 e) ec12990_2713_1_103 (ec12990_2713_1_551 e)) (ec12990_2713_1_143 e).2.1))))) (ec12990_2713_1_462 e ec12990_2713_1_126 Bool.true (nat_lit 999551) (ec12990_2713_1_457 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (nat_lit 0) ec12990_2713_1_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_2713_1_455 e)) (ec12990_2713_1_640 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec12990_2713_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_552 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_414 ec12990_2713_1_552) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_617 e ec12990_2713_1_414 ec12990_2713_1_552 Bool.false Bool.false (ec12990_2713_1_729 e)

private theorem ec12990_2713_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2713_1_179 e) ec12990_2713_1_75 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2713_1_179 e) ec12990_2713_1_75) (ec12990_2713_1_205 e) ec12990_2713_1_235 (ec12990_2713_1_34 (nat_lit 64) (ec12990_2713_1_179 e) ec12990_2713_1_45 ((ec12990_2713_1_143 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_167 (ec12990_2713_1_52 e) ec12990_2713_1_169 (ec12990_2713_1_22 e ec_h0)))) (ec12990_2713_1_731 e ec_h0)

private theorem ec12990_2713_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_2713_1_75 (ec12990_2713_1_179 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec12990_2713_1_179 e) ec12990_2713_1_75 (ec12990_2713_1_733 e ec_h0)

private theorem ec12990_2713_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_2713_1_271 e) (ec12990_2713_1_254 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_242 ec12990_2713_1_217) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_616 e (ec12990_2713_1_271 e) (ec12990_2713_1_254 e) ec12990_2713_1_242 ec12990_2713_1_217 (ec12990_2713_1_610 e ec12990_2713_1_88 (ec12990_2713_1_271 e) (ec12990_2713_1_496 e) (ec12990_2713_1_703 e)) (ec12990_2713_1_612 e ec12990_2713_1_44 (ec12990_2713_1_254 e) (ec12990_2713_1_294 e) (ec12990_2713_1_707 e))

private theorem ec12990_2713_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_2713_1_251 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_271 e) ec12990_2713_1_190) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_321 ec12990_2713_1_411) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_616 e (ec12990_2713_1_251 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_271 e) ec12990_2713_1_190) ec12990_2713_1_321 ec12990_2713_1_411 (ec12990_2713_1_610 e ec12990_2713_1_174 (ec12990_2713_1_251 e) (ec12990_2713_1_599 e) (ec12990_2713_1_613 e)) (ec12990_2713_1_722 e)

private theorem ec12990_2713_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec12990_2713_1_181 ec12990_2713_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_279 ec12990_2713_1_223) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_619 e ec12990_2713_1_181 ec12990_2713_1_68 ec12990_2713_1_279 ec12990_2713_1_223 (ec12990_2713_1_615 e ec12990_2713_1_170 ec12990_2713_1_265 (nat_lit 100) (ec12990_2713_1_610 e ec12990_2713_1_122 ec12990_2713_1_170 (ec12990_2713_1_549 e) (ec12990_2713_1_699 e))) (ec12990_2713_1_618 e ec12990_2713_1_45 ec12990_2713_1_209 (nat_lit 70) (ec12990_2713_1_711 e))

private theorem ec12990_2713_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_279 ec12990_2713_1_223) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_749 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec12990_2713_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_203 e) (ec12990_2713_1_43 e))) (Nat.add ec12990_2713_1_200 ec12990_2713_1_252) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_2713_1_609 e) (ec12990_2713_1_203 e) (ec12990_2713_1_43 e) ec12990_2713_1_200 ec12990_2713_1_252 (ec12990_2713_1_610 e (nat_lit 1) (ec12990_2713_1_203 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7231123676894144234659600)) (ec12990_2713_1_712 e)) (ec12990_2713_1_610 e ec12990_2713_1_108 (ec12990_2713_1_43 e) (ec12990_2713_1_540 e) (ec12990_2713_1_702 e))

private theorem ec12990_2713_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 2)) ec12990_2713_1_402) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_614 e ec12990_2713_1_402 Bool.true (nat_lit 2) (ec12990_2713_1_750 e)

private theorem ec12990_2713_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2713_1_609 e) (ec12990_2713_1_251 e) ec12990_2713_1_314 → @Eq Real (ec12990_2713_1_251 e) (ec12990_2713_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_368 ec12990_2713_1_314) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_620 e (ec12990_2713_1_229 e) (ec12990_2713_1_251 e) ec12990_2713_1_368 ec12990_2713_1_314 (ec12990_2713_1_751 e)

private theorem ec12990_2713_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_409 ec12990_2713_1_539) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_617 e ec12990_2713_1_409 ec12990_2713_1_539 Bool.true Bool.false (ec12990_2713_1_757 e)

private theorem ec12990_2713_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_251 e) (ec12990_2713_1_229 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_368 ec12990_2713_1_314) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_761 e (ec12990_2713_1_612 e ec12990_2713_1_174 (ec12990_2713_1_251 e) (ec12990_2713_1_599 e) (ec12990_2713_1_613 e))

private theorem ec12990_2713_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_368 ec12990_2713_1_314) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_771 e (ec12990_2713_1_532 e ec_h0)

private theorem ec12990_2713_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_477) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_614 e ec12990_2713_1_477 Bool.false (nat_lit 99) (ec12990_2713_1_772 e ec_h0)

private theorem ec12990_2713_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_557 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_479 ec12990_2713_1_557) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_617 e ec12990_2713_1_479 ec12990_2713_1_557 Bool.false Bool.true (ec12990_2713_1_780 e ec_h0)

private theorem ec12990_2713_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_432 ec12990_2713_1_424) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_617 e ec12990_2713_1_432 ec12990_2713_1_424 Bool.false Bool.false (ec12990_2713_1_614 e ec12990_2713_1_426 Bool.false (nat_lit 97999) (ec12990_2713_1_620 e (ec12990_2713_1_179 e) (ec12990_2713_1_207 e) ec12990_2713_1_297 ec12990_2713_1_278 (ec12990_2713_1_610 e ec12990_2713_1_151 (ec12990_2713_1_179 e) (ec12990_2713_1_572 e) (ec12990_2713_1_694 e)) (ec12990_2713_1_612 e ec12990_2713_1_140 (ec12990_2713_1_207 e) (ec12990_2713_1_560 e) (ec12990_2713_1_697 e)) (ec12990_2713_1_196 e))) (ec12990_2713_1_614 e ec12990_2713_1_419 Bool.false (nat_lit 99) (ec12990_2713_1_621 e (ec12990_2713_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec12990_2713_1_67 e)) ec12990_2713_1_233 ec12990_2713_1_315 (ec12990_2713_1_610 e ec12990_2713_1_65 (ec12990_2713_1_201 e) (ec12990_2713_1_428 e) (ec12990_2713_1_706 e)) (ec12990_2713_1_618 e (ec12990_2713_1_67 e) ec12990_2713_1_307 (nat_lit 20) (ec12990_2713_1_693 e)) (ec12990_2713_1_144 e).2.1))

private theorem ec12990_2713_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_2713_1_254 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_201 e) (ec12990_2713_1_43 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_221 ec12990_2713_1_397) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_621 e (ec12990_2713_1_254 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2713_1_201 e) (ec12990_2713_1_43 e)) ec12990_2713_1_221 ec12990_2713_1_397 (ec12990_2713_1_610 e ec12990_2713_1_44 (ec12990_2713_1_254 e) (ec12990_2713_1_294 e) (ec12990_2713_1_707 e)) (ec12990_2713_1_730 e)

private theorem ec12990_2713_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_221 ec12990_2713_1_397) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_814 e ((ec12990_2713_1_216 e).2.2.2.2.2.2.2.2.2.2.1 ((ec12990_2713_1_216 e).1 ((ec12990_2713_1_144 e).1 (ec12990_2713_1_367 e ec_h0)) (ec12990_2713_1_141 e ec_h0)))

private theorem ec12990_2713_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_2713_1_452) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_614 e ec12990_2713_1_452 Bool.false (nat_lit 99) (ec12990_2713_1_820 e ec_h0)

private theorem ec12990_2713_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_224 ec12990_2713_1_287) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_723 e (ec12990_2713_1_736 e ec_h0)

private theorem ec12990_2713_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.mul (Nat.succ (nat_lit 97999)) ec12990_2713_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_614 e ec12990_2713_1_404 Bool.true (nat_lit 97999) (ec12990_2713_1_842 e ec_h0)

private theorem ec12990_2713_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_413 ec12990_2713_1_503) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_617 e ec12990_2713_1_413 ec12990_2713_1_503 Bool.true Bool.false (ec12990_2713_1_847 e ec_h0)

private theorem ec12990_2713_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_441 ec12990_2713_1_469) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_617 e ec12990_2713_1_441 ec12990_2713_1_469 Bool.false Bool.false (ec12990_2713_1_614 e ec12990_2713_1_427 Bool.false (nat_lit 97999) (ec12990_2713_1_616 e (ec12990_2713_1_207 e) (ec12990_2713_1_67 e) ec12990_2713_1_276 ec12990_2713_1_307 (ec12990_2713_1_610 e ec12990_2713_1_140 (ec12990_2713_1_207 e) (ec12990_2713_1_560 e) (ec12990_2713_1_697 e)) (ec12990_2713_1_693 e) (ec12990_2713_1_366 e ec_h0))) (ec12990_2713_1_822 e ec_h0)

private theorem ec12990_2713_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_409 ec12990_2713_1_539) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2713_1_763 e (ec12990_2713_1_804 e)

private theorem ec12990_2713_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_414 ec12990_2713_1_552) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_732 e (ec12990_2713_1_877 e ec_h0)

private theorem ec12990_2713_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) ec12990_2713_1_590 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2713_1_609 e) (Nat.add ec12990_2713_1_571 ec12990_2713_1_590) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_617 e ec12990_2713_1_571 ec12990_2713_1_590 Bool.false Bool.true (ec12990_2713_1_941 e ec_h0)

private theorem ec12990_2713_1_1001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2713_1_504 e ec_h0

private theorem ec12990_2713_1_1002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2713_1_244 e) (ec12990_2713_1_270 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2713_1_244 e) (ec12990_2713_1_270 e)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 7231123676894144234659600) ec12990_2713_1_180 (ec12990_2713_1_607 e) (Nat.add ec12990_2713_1_600 ec12990_2713_1_636) (ec12990_2713_1_617 e ec12990_2713_1_600 ec12990_2713_1_636 Bool.true Bool.true (ec12990_2713_1_617 e ec12990_2713_1_467 ec12990_2713_1_564 Bool.true Bool.true (ec12990_2713_1_617 e ec12990_2713_1_396 ec12990_2713_1_237 Bool.false Bool.true (ec12990_2713_1_614 e ec12990_2713_1_376 Bool.false (nat_lit 99) (ec12990_2713_1_747 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_2713_1_259 e) (ec12990_2713_1_243 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.threshold_le e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 36) ec12990_2713_1_33 (ec12990_2713_1_422 e) (Nat.add ec12990_2713_1_104 ec12990_2713_1_161) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_259 e) (nat_lit 0) (ec12990_2713_1_50 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_2713_1_437 e)) (ec12990_2713_1_435 e (nat_lit 1) (ec12990_2713_1_259 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec12990_2713_1_568 e)) (nat_lit 7) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_2713_1_437 e) ec12990_2713_1_104 ec12990_2713_1_161 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_2713_1_437 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_244 e) (nat_lit 0) ec12990_2713_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_2713_1_437 e)) (ec12990_2713_1_438 e ec12990_2713_1_10 (ec12990_2713_1_244 e) (ec12990_2713_1_292 e) (ec12990_2713_1_436 e)) (ec12990_2713_1_1001 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_2713_1_437 e) (ec12990_2713_1_244 e) (ec12990_2713_1_270 e) ec12990_2713_1_80 ec12990_2713_1_92 (ec12990_2713_1_435 e ec12990_2713_1_10 (ec12990_2713_1_244 e) (ec12990_2713_1_292 e) (ec12990_2713_1_436 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_2713_1_437 e) (ec12990_2713_1_259 e) ec12990_2713_1_66 (nat_lit 8) (ec12990_2713_1_438 e (nat_lit 1) (ec12990_2713_1_259 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec12990_2713_1_568 e))) h)))))) (ec12990_2713_1_614 e ec12990_2713_1_225 Bool.true (nat_lit 1807780919223536058367789) (ec12990_2713_1_619 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (nat_lit 0) ec12990_2713_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_2713_1_609 e)) (ec12990_2713_1_711 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec12990_2713_1_915 e)) (ec12990_2713_1_946 e ec_h0 (ec12990_2713_1_789 e ec_h0 (ec12990_2713_1_850 e ec_h0 (ec12990_2713_1_614 e ec12990_2713_1_499 Bool.false (nat_lit 99) (ec12990_2713_1_748 e (ec12990_2713_1_34 (nat_lit 3) (ec12990_2713_1_244 e) (ec12990_2713_1_259 e) (ec12990_2713_1_1001 e ec_h0) h))))))) ((by decide +kernel))

private theorem ec12990_2713_1_1003_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → (@LT.lt Real Real.instLT (ec12990_2713_1_270 e) (ec12990_2713_1_244 e) → False) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_s841 (ec12990_2713_1_244 e) (ec12990_2713_1_270 e) (ec12990_2713_1_1002 e ec_h0)

end Demo

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_1003_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec12990_2713_1_1003_s841_oai
