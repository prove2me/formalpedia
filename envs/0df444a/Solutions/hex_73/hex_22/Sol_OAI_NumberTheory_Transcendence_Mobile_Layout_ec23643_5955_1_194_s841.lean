-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_5955_1_194_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:10:17.243569+00:00
-- url     : https://prove2.me/submissions/2f9ac732-71f9-41a0-b468-7e233282be14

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
import Definitions.hex_bc.hex_35.Def_OAIQ841OZ024
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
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
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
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
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}

variable [Big e]

private theorem ec23643_5955_1_2 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec23643_5955_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec23643_5955_1_2 e ec_h0).1

private theorem ec23643_5955_1_9 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec23643_5955_1_2 e ec_h0).2

private theorem ec23643_5955_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec23643_5955_1_9 e ec_h0).1

private theorem ec23643_5955_1_24 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_17 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5955_1_17 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_17 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5955_1_17 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5955_1_17 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_17 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_17 e) → @LE.le Real Real.instLE (ec23643_5955_1_17 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5955_1_17 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec23643_5955_1_17 e)

private theorem ec23643_5955_1_25 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE d (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) d → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE d (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) d → @LE.le Real Real.instLE d (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_4 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false d))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_4 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false d)))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_5955_1_4 e) d).2.2.2.2.2

private theorem ec23643_5955_1_30 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_16 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_16 e) → @LT.lt Real Real.instLT (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_5955_1_16 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_5955_1_16 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_16 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_16 e) → @LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_5955_1_16 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_5955_1_16 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_16 e) → @LE.le Real Real.instLE (ec23643_5955_1_16 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_16 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_4 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_16 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_4 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)

private theorem ec23643_5955_1_34 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_16 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_16 e) → @LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_5955_1_16 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_5955_1_16 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_16 e) → @LE.le Real Real.instLE (ec23643_5955_1_16 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_16 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_4 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_16 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_4 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_5955_1_30 e).2.2.2.2

private theorem ec23643_5955_1_42 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5955_1_4 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_5955_1_18 (ec23643_5955_1_4 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec23643_5955_1_9 e ec_h0).2

private theorem ec23643_5955_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_17 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5955_1_17 e) ec23643_5955_1_12)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5955_1_17 e) ec23643_5955_1_12)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_5955_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_17 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_17 e) → @LE.le Real Real.instLE (ec23643_5955_1_17 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5955_1_17 e) ec23643_5955_1_12) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_5955_1_24 e ec23643_5955_1_12 ((by decide +kernel))).2

private theorem ec23643_5955_1_55 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_5955_1_49)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_5955_1_49)) ec23643_5955_1_49) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec23643_5955_1_49

private theorem ec23643_5955_1_59 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_5955_1_49) :=
  ec23643_5955_1_55.1

private theorem ec23643_5955_1_63 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5955_1_4 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5955_1_4 e) (ec23643_5955_1_42 e ec_h0)

private theorem ec23643_5955_1_77 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_5955_1_71 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_5955_1_71 e))) (ec23643_5955_1_71 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_5955_1_71 e)

private theorem ec23643_5955_1_78 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_5955_1_71 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_5955_1_77 e).1

private theorem ec23643_5955_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec23643_5955_1_30 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5955_1_75 e) (ec23643_5955_1_16 e) (ec23643_5955_1_78 e) (ec23643_5955_1_10 e ec_h0)) (ec23643_5955_1_42 e ec_h0)

private theorem ec23643_5955_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) ec23643_5955_1_35 (ec23643_5955_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e)

private theorem ec23643_5955_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 410784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 410784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e)

private theorem ec23643_5955_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 410784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 410784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5955_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e)

private theorem ec23643_5955_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 410784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 410784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5955_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e)

private theorem ec23643_5955_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_138 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_138 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_138 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5955_1_138 e)

private theorem ec23643_5955_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_138 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_138 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_5955_1_138 e)

private theorem ec23643_5955_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5955_1_138 e)

private theorem ec23643_5955_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_138 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_138 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_5955_1_138 e)

private theorem ec23643_5955_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_138 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_138 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_5955_1_138 e)

private theorem ec23643_5955_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d)

private theorem ec23643_5955_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5955_1_50 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d)

private theorem ec23643_5955_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_50 (ec23643_5955_1_149 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d)

private theorem ec23643_5955_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5955_1_50 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d)

private theorem ec23643_5955_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_150 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_150 e d) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_5955_1_150 e d)

private theorem ec23643_5955_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_150 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_150 e d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5955_1_150 e d)

private theorem ec23643_5955_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_150 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5955_1_150 e d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_5955_1_150 e d)

private theorem ec23643_5955_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5955_1_150 e d)

private theorem ec23643_5955_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) ec23643_5955_1_29 (ec23643_5955_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5955_1_139 e ec23643_5955_1_29 ec23643_5955_1_65 (ec23643_5955_1_130 e) (ec23643_5955_1_137 e)

private theorem ec23643_5955_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_45 (ec23643_5955_1_148 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_151 e d ec23643_5955_1_45 (ec23643_5955_1_69 e) (ec23643_5955_1_148 e d) (ec23643_5955_1_153 e d)

private theorem ec23643_5955_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) ec23643_5955_1_26 (ec23643_5955_1_121 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5955_1_139 e ec23643_5955_1_26 (ec23643_5955_1_83 e) (ec23643_5955_1_121 e) (ec23643_5955_1_160 e)

private theorem ec23643_5955_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) ec23643_5955_1_19 (ec23643_5955_1_115 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5955_1_139 e ec23643_5955_1_19 (ec23643_5955_1_22 e) (ec23643_5955_1_115 e) (ec23643_5955_1_162 e)

private theorem ec23643_5955_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e)) (ec23643_5955_1_22 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5955_1_35 ec23643_5955_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5955_1_141 e ec23643_5955_1_19 (ec23643_5955_1_22 e) (ec23643_5955_1_115 e) (ec23643_5955_1_162 e)

private theorem ec23643_5955_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_40 (ec23643_5955_1_134 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_151 e d ec23643_5955_1_40 (ec23643_5955_1_86 e) (ec23643_5955_1_134 e d) (ec23643_5955_1_161 e d)

private theorem ec23643_5955_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) ec23643_5955_1_14 ec23643_5955_1_96 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5955_1_139 e ec23643_5955_1_14 (ec23643_5955_1_81 e) ec23643_5955_1_96 (ec23643_5955_1_163 e)

private theorem ec23643_5955_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) ec23643_5955_1_1 ec23643_5955_1_74 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5955_1_139 e ec23643_5955_1_1 ec23643_5955_1_18 ec23643_5955_1_74 (ec23643_5955_1_166 e)

private theorem ec23643_5955_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_32 (ec23643_5955_1_132 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_151 e d ec23643_5955_1_32 (ec23643_5955_1_3 d) (ec23643_5955_1_132 e d) (ec23643_5955_1_165 e d)

private theorem ec23643_5955_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_28 (ec23643_5955_1_128 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_151 e d ec23643_5955_1_28 (ec23643_5955_1_33 e d) (ec23643_5955_1_128 e) (ec23643_5955_1_168 e d)

private theorem ec23643_5955_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_27 (ec23643_5955_1_127 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_151 e d ec23643_5955_1_27 (ec23643_5955_1_11 e) (ec23643_5955_1_127 e) (ec23643_5955_1_169 e d)

private theorem ec23643_5955_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_21 (ec23643_5955_1_122 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_151 e d ec23643_5955_1_21 (ec23643_5955_1_23 e) (ec23643_5955_1_122 e) (ec23643_5955_1_170 e d)

private theorem ec23643_5955_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_15 (ec23643_5955_1_113 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_151 e d ec23643_5955_1_15 (ec23643_5955_1_48 e) (ec23643_5955_1_113 e) (ec23643_5955_1_171 e d)

private theorem ec23643_5955_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_0 (ec23643_5955_1_92 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_151 e d ec23643_5955_1_0 (ec23643_5955_1_71 e) (ec23643_5955_1_92 e) (ec23643_5955_1_172 e d)

private theorem ec23643_5955_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) (Nat.add ec23643_5955_1_106 ec23643_5955_1_109) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Real) ↦ ec23643_5955_1_158 e d ec23643_5955_1_106 ec23643_5955_1_109 Bool.false Bool.false (ec23643_5955_1_155 e d (ec23643_5955_1_71 e) (ec23643_5955_1_85 e) ec23643_5955_1_72 ec23643_5955_1_64 (ec23643_5955_1_154 e d ec23643_5955_1_0 (ec23643_5955_1_71 e) (ec23643_5955_1_92 e) (ec23643_5955_1_172 e d)) (ec23643_5955_1_152 e d (nat_lit 1) (ec23643_5955_1_85 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec23643_5955_1_173 e d)) (ec23643_5955_1_77 e).2) (ec23643_5955_1_157 e d (ec23643_5955_1_85 e) (ec23643_5955_1_23 e) ec23643_5955_1_62 ec23643_5955_1_88 (ec23643_5955_1_154 e d (nat_lit 1) (ec23643_5955_1_85 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec23643_5955_1_173 e d)) (ec23643_5955_1_152 e d ec23643_5955_1_21 (ec23643_5955_1_23 e) (ec23643_5955_1_122 e) (ec23643_5955_1_170 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec23643_5955_1_75 e) (ec23643_5955_1_16 e) (ec23643_5955_1_10 e ec_h0) (ec23643_5955_1_78 e)))

private theorem ec23643_5955_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) (Nat.add ec23643_5955_1_118 ec23643_5955_1_125) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Real) ↦ ec23643_5955_1_158 e d ec23643_5955_1_118 ec23643_5955_1_125 Bool.false Bool.false (ec23643_5955_1_156 e d (ec23643_5955_1_86 e) (ec23643_5955_1_69 e) ec23643_5955_1_99 ec23643_5955_1_100 (ec23643_5955_1_154 e d ec23643_5955_1_40 (ec23643_5955_1_86 e) (ec23643_5955_1_134 e d) (ec23643_5955_1_161 e d)) (ec23643_5955_1_152 e d ec23643_5955_1_45 (ec23643_5955_1_69 e) (ec23643_5955_1_148 e d) (ec23643_5955_1_153 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_5955_1_69 e)).2) (ec23643_5955_1_174 e ec_h0 d)

private theorem ec23643_5955_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) ec23643_5955_1_159 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) (Nat.add ec23643_5955_1_136 ec23643_5955_1_159) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Real) ↦ ec23643_5955_1_158 e d ec23643_5955_1_136 ec23643_5955_1_159 Bool.false Bool.true (ec23643_5955_1_175 e ec_h0 d)

private theorem ec23643_5955_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5955_1_50 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_152 e d

private theorem ec23643_5955_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_28 (ec23643_5955_1_128 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_169 e d

private theorem ec23643_5955_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5955_1_50 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_154 e d

private theorem ec23643_5955_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_21 (ec23643_5955_1_122 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_171 e d

private theorem ec23643_5955_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5955_1_4 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_5955_1_63 e ec_h0

private theorem ec23643_5955_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_40 (ec23643_5955_1_134 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_165 e d

private theorem ec23643_5955_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_5955_1_8 e ec_h0

private theorem ec23643_5955_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE d (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) d → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE d (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5955_1_4 e) → @LE.le Real Real.instLE (ec23643_5955_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) d → @LE.le Real Real.instLE d (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_4 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false d))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_4 e) d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5955_1_4 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false d)))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_25 e d

private theorem ec23643_5955_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5955_1_150 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_158 e d

private theorem ec23643_5955_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5955_1_16 e) (ec23643_5955_1_4 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_5955_1_123 e ec_h0

private theorem ec23643_5955_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) ec23643_5955_1_32 (ec23643_5955_1_132 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) ↦ ec23643_5955_1_168 e d

private theorem ec23643_5955_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real), Not (@LE.le Real Real.instLE (ec23643_5955_1_31 e d) (ec23643_5955_1_41 e)) → @LT.lt Real Real.instLT (ec23643_5955_1_41 e) (ec23643_5955_1_188 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Real) (h : Not (@LE.le Real Real.instLE (ec23643_5955_1_31 e d) (ec23643_5955_1_41 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec23643_5955_1_188 e d) (ec23643_5955_1_41 e) h

private theorem ec23643_5955_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Real), Not (@LE.le Real Real.instLE (ec23643_5955_1_31 e d) (ec23643_5955_1_41 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5955_1_188 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Real) (h : Not (@LE.le Real Real.instLE (ec23643_5955_1_31 e d) (ec23643_5955_1_41 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5955_1_41 e) (ec23643_5955_1_188 e d) ((ec23643_5955_1_34 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23643_5955_1_6 e)).1 (ec23643_5955_1_182 e ec_h0)) (ec23643_5955_1_192 e d h)

private theorem ec23643_5955_1_194_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Real), @LE.le Real Real.instLE d (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) → Not (@LE.le Real Real.instLE (ec23643_5955_1_31 e d) (ec23643_5955_1_41 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Real) (hb : @LE.le Real Real.instLE d (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (h : Not (@LE.le Real Real.instLE (ec23643_5955_1_31 e d) (ec23643_5955_1_41 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 410784) ec23643_5955_1_35 (ec23643_5955_1_133 e) (Nat.add ec23643_5955_1_129 ec23643_5955_1_147) (ec23643_5955_1_142 e ec23643_5955_1_129 ec23643_5955_1_147 Bool.true Bool.false (ec23643_5955_1_142 e ec23643_5955_1_110 ec23643_5955_1_116 Bool.false Bool.true (ec23643_5955_1_143 e ec23643_5955_1_108 Bool.false (nat_lit 996) (ec23643_5955_1_146 e ec23643_5955_1_65 (ec23643_5955_1_22 e) ec23643_5955_1_82 ec23643_5955_1_60 (ec23643_5955_1_140 e ec23643_5955_1_29 ec23643_5955_1_65 (ec23643_5955_1_130 e) (ec23643_5955_1_137 e)) (ec23643_5955_1_164 e) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec23643_5955_1_58 (ec23643_5955_1_17 e) (ec23643_5955_1_185 e ec_h0) ec23643_5955_1_59))) (ec23643_5955_1_142 e ec23643_5955_1_66 ec23643_5955_1_105 Bool.true Bool.false (ec23643_5955_1_143 e ec23643_5955_1_51 Bool.true (nat_lit 99699) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5955_1_138 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_5955_1_18 (nat_lit 0) ec23643_5955_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_5955_1_138 e)) (ec23643_5955_1_141 e ec23643_5955_1_1 ec23643_5955_1_18 ec23643_5955_1_74 (ec23643_5955_1_166 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec23643_5955_1_143 e ec23643_5955_1_102 Bool.false (nat_lit 996) (ec23643_5955_1_145 e ec23643_5955_1_49 ec23643_5955_1_65 ec23643_5955_1_39 ec23643_5955_1_79 (ec23643_5955_1_140 e (nat_lit 1) ec23643_5955_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 410784)) (ec23643_5955_1_167 e)) (ec23643_5955_1_141 e ec23643_5955_1_29 ec23643_5955_1_65 (ec23643_5955_1_130 e) (ec23643_5955_1_137 e)) ec23643_5955_1_55.2)))) (ec23643_5955_1_142 e ec23643_5955_1_119 ec23643_5955_1_124 Bool.false Bool.false (ec23643_5955_1_142 e ec23643_5955_1_104 ec23643_5955_1_101 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5955_1_138 e) (ec23643_5955_1_81 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec23643_5955_1_22 e)) ec23643_5955_1_53 ec23643_5955_1_67 (ec23643_5955_1_140 e ec23643_5955_1_14 (ec23643_5955_1_81 e) ec23643_5955_1_96 (ec23643_5955_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5955_1_138 e) (ec23643_5955_1_22 e) ec23643_5955_1_60 (nat_lit 3) (ec23643_5955_1_164 e)) (ec23643_5955_1_24 e ec23643_5955_1_13 ((by decide +kernel))).2.2.1) (ec23643_5955_1_143 e ec23643_5955_1_98 Bool.false (nat_lit 996) (ec23643_5955_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_5955_1_18) ec23643_5955_1_49 ec23643_5955_1_52 ec23643_5955_1_38 (ec23643_5955_1_144 e ec23643_5955_1_18 ec23643_5955_1_44 (nat_lit 100) (ec23643_5955_1_140 e ec23643_5955_1_1 ec23643_5955_1_18 ec23643_5955_1_74 (ec23643_5955_1_166 e))) (ec23643_5955_1_141 e (nat_lit 1) ec23643_5955_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 410784)) (ec23643_5955_1_167 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec23643_5955_1_49 ec23643_5955_1_18 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))))) (ec23643_5955_1_142 e ec23643_5955_1_107 ec23643_5955_1_103 Bool.false Bool.false (ec23643_5955_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec23643_5955_1_22 e)) (ec23643_5955_1_83 e) ec23643_5955_1_73 ec23643_5955_1_68 (ec23643_5955_1_144 e (ec23643_5955_1_22 e) ec23643_5955_1_61 (nat_lit 1000) (ec23643_5955_1_140 e ec23643_5955_1_19 (ec23643_5955_1_22 e) (ec23643_5955_1_115 e) (ec23643_5955_1_162 e))) (ec23643_5955_1_141 e ec23643_5955_1_26 (ec23643_5955_1_83 e) (ec23643_5955_1_121 e) (ec23643_5955_1_160 e)) (ec23643_5955_1_43 e).2.1) (ec23643_5955_1_146 e (ec23643_5955_1_83 e) (ec23643_5955_1_81 e) ec23643_5955_1_70 ec23643_5955_1_54 (ec23643_5955_1_140 e ec23643_5955_1_26 (ec23643_5955_1_83 e) (ec23643_5955_1_121 e) (ec23643_5955_1_160 e)) (ec23643_5955_1_141 e ec23643_5955_1_14 (ec23643_5955_1_81 e) ec23643_5955_1_96 (ec23643_5955_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec23643_5955_1_71 e) (ec23643_5955_1_69 e) ((ec23643_5955_1_43 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_5955_1_58 (ec23643_5955_1_17 e) ec23643_5955_1_59 (ec23643_5955_1_185 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 36) ec23643_5955_1_50 (ec23643_5955_1_149 e d) (Nat.add ec23643_5955_1_136 ec23643_5955_1_159) (ec23643_5955_1_71 e) (ec23643_5955_1_69 e) (ec23643_5955_1_57 ec23643_5955_1_0) (ec23643_5955_1_56 ec23643_5955_1_45) (ec23643_5955_1_177 e d ec23643_5955_1_0 (ec23643_5955_1_71 e) (ec23643_5955_1_92 e) (ec23643_5955_1_172 e d)) (ec23643_5955_1_180 e d ec23643_5955_1_45 (ec23643_5955_1_69 e) (ec23643_5955_1_148 e d) (ec23643_5955_1_153 e d)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec23643_5955_1_176 e ec_h0 d (ec23643_5955_1_189 e d ec23643_5955_1_131 ec23643_5955_1_135 Bool.true Bool.false (ec23643_5955_1_189 e d ec23643_5955_1_120 ec23643_5955_1_112 Bool.false Bool.true (ec23643_5955_1_155 e d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5955_1_23 e) (ec23643_5955_1_11 e)) (ec23643_5955_1_48 e) ec23643_5955_1_111 ec23643_5955_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec23643_5955_1_179 e d) (ec23643_5955_1_23 e) (ec23643_5955_1_11 e) ec23643_5955_1_87 ec23643_5955_1_89 (ec23643_5955_1_180 e d ec23643_5955_1_21 (ec23643_5955_1_23 e) (ec23643_5955_1_122 e) (ec23643_5955_1_170 e d)) (ec23643_5955_1_180 e d ec23643_5955_1_27 (ec23643_5955_1_11 e) (ec23643_5955_1_127 e) (ec23643_5955_1_178 e d))) (ec23643_5955_1_177 e d ec23643_5955_1_15 (ec23643_5955_1_48 e) (ec23643_5955_1_113 e) (ec23643_5955_1_181 e d)) ((ec23643_5955_1_34 e).2.2.2.2.2.2.1 (ec23643_5955_1_190 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5955_1_179 e d) (ec23643_5955_1_48 e) (ec23643_5955_1_187 e d) ec23643_5955_1_80 ec23643_5955_1_93 (ec23643_5955_1_180 e d ec23643_5955_1_15 (ec23643_5955_1_48 e) (ec23643_5955_1_113 e) (ec23643_5955_1_181 e d)) (ec23643_5955_1_177 e d ec23643_5955_1_28 (ec23643_5955_1_187 e d) (ec23643_5955_1_128 e) (ec23643_5955_1_191 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec23643_5955_1_41 e) (ec23643_5955_1_188 e d) (ec23643_5955_1_192 e d h) (ec23643_5955_1_190 e ec_h0)))) (ec23643_5955_1_189 e d ec23643_5955_1_126 ec23643_5955_1_117 Bool.false Bool.false (ec23643_5955_1_156 e d (ec23643_5955_1_187 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5955_1_11 e) (ec23643_5955_1_3 d)) ec23643_5955_1_91 ec23643_5955_1_114 (ec23643_5955_1_180 e d ec23643_5955_1_28 (ec23643_5955_1_187 e d) (ec23643_5955_1_128 e) (ec23643_5955_1_191 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_5955_1_179 e d) (ec23643_5955_1_11 e) (ec23643_5955_1_3 d) ec23643_5955_1_90 ec23643_5955_1_94 (ec23643_5955_1_177 e d ec23643_5955_1_27 (ec23643_5955_1_11 e) (ec23643_5955_1_127 e) (ec23643_5955_1_178 e d)) (ec23643_5955_1_177 e d ec23643_5955_1_32 (ec23643_5955_1_3 d) (ec23643_5955_1_184 e d) (ec23643_5955_1_183 e d))) ((ec23643_5955_1_186 e d).2.2.2.2.2.1 (ec23643_5955_1_193 e ec_h0 d h))) (ec23643_5955_1_157 e d (ec23643_5955_1_3 d) (ec23643_5955_1_86 e) ec23643_5955_1_95 ec23643_5955_1_97 (ec23643_5955_1_180 e d ec23643_5955_1_32 (ec23643_5955_1_3 d) (ec23643_5955_1_184 e d) (ec23643_5955_1_183 e d)) (ec23643_5955_1_177 e d ec23643_5955_1_40 (ec23643_5955_1_86 e) (ec23643_5955_1_134 e d) (ec23643_5955_1_161 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false d (ec23643_5955_1_76 e) hb (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec23643_5955_1_188 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec23643_5955_1_186 e d).1 (ec23643_5955_1_182 e ec_h0)) (ec23643_5955_1_193 e ec_h0 d h)))))))))))))) ((by decide +kernel))

/-! ## The mobile obstruction -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_5955_1_194_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_5955_1_194_s841_oai
