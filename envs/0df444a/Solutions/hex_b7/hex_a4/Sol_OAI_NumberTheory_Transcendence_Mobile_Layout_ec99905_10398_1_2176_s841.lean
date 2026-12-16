-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2176_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:00:24.992875+00:00
-- url     : https://prove2.me/submissions/dc2b8cd2-76e5-485e-902a-028c8b93e964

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
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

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

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

theorem weak_le (b : Bool) (x y : ℝ) (h : x ≤ y) (hx : 0 ≤ x) (hy : 0 ≤ L b y) :
    L b x ≤ L b y := by
  rcases hx.eq_or_lt with e|p
  · simpa [← e, L_eq] using hy
  · exact L_le p h

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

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
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large_s841, e.valid.k_ge, e.ellScale_s841.2.2, e.valid.b_pos, e.valid.b_le⟩

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

private theorem ec99905_10398_1_35 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_10398_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).2

private theorem ec99905_10398_1_49 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_44 e ec_h0).2.2

private theorem ec99905_10398_1_99 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 24) ec99905_10398_1_69

private theorem ec99905_10398_1_106 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 24) ec99905_10398_1_69

private theorem ec99905_10398_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 24) ec99905_10398_1_69

private theorem ec99905_10398_1_121 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec99905_10398_1_69), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 s ec99905_10398_1_69 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 24) ec99905_10398_1_69

private theorem ec99905_10398_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (@LT.lt Real Real.instLT (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_10398_1_88 e)

private theorem ec99905_10398_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_217 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_10398_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_224 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s ec99905_10398_1_109 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_10398_1_71 (ec99905_10398_1_61 e) (ec99905_10398_1_49 e ec_h0).1

private theorem ec99905_10398_1_436 :
    @Eq Real ec99905_10398_1_172 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_10398_1_172 ec99905_10398_1_86 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_71)

private theorem ec99905_10398_1_566 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_10398_1_396 ec99905_10398_1_86 Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 5))

private theorem ec99905_10398_1_596 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_172 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_436

private theorem ec99905_10398_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_674 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_69 d) :=
  ec99905_10398_1_112 ec99905_10398_1_616

private theorem ec99905_10398_1_677 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 ec99905_10398_1_69 ec99905_10398_1_616 :=
  ec99905_10398_1_121 ec99905_10398_1_616

private theorem ec99905_10398_1_679 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_69 d) :=
  ec99905_10398_1_106 ec99905_10398_1_616

private theorem ec99905_10398_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_592 e) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_592 e) ec99905_10398_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_592 e) ec99905_10398_1_396

private theorem ec99905_10398_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_112 (ec99905_10398_1_734 e)

private theorem ec99905_10398_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) ec99905_10398_1_69 (ec99905_10398_1_734 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_121 (ec99905_10398_1_734 e)

private theorem ec99905_10398_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_69 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_106 (ec99905_10398_1_734 e)

private theorem ec99905_10398_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (ec99905_10398_1_143 e) ec99905_10398_1_596 (ec99905_10398_1_367 e ec_h0).1

private theorem ec99905_10398_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_748 e) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_748 e) ec99905_10398_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_748 e) ec99905_10398_1_396

private theorem ec99905_10398_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_10398_1_592 e) (ec99905_10398_1_88 e) Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_396 (ec99905_10398_1_88 e) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 5)))

private theorem ec99905_10398_1_1015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) ec99905_10398_1_57 (ec99905_10398_1_987 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)

private theorem ec99905_10398_1_1016 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_57 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)

private theorem ec99905_10398_1_1018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_57 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e)

private theorem ec99905_10398_1_1047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_1024 e)

private theorem ec99905_10398_1_1048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_1024 e)

private theorem ec99905_10398_1_1049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_1024 e)

private theorem ec99905_10398_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) ec99905_10398_1_109 (ec99905_10398_1_1024 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_1024 e)

private theorem ec99905_10398_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1046 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1046 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1046 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1046 e)

private theorem ec99905_10398_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1046 e)

private theorem ec99905_10398_1_1103 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 ec99905_10398_1_9 ec99905_10398_1_266 :=
  ec99905_10398_1_99 ec99905_10398_1_616 ec99905_10398_1_9 ec99905_10398_1_396 ec99905_10398_1_266 ec99905_10398_1_677

private theorem ec99905_10398_1_1122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_748 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 7) (ec99905_10398_1_440 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_10398_1_748 e) (ec99905_10398_1_440 e) Bool.false (nat_lit 7) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_393 (ec99905_10398_1_440 e) Bool.false (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 7)))

private theorem ec99905_10398_1_1152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_1126 e)

private theorem ec99905_10398_1_1153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) ec99905_10398_1_109 (ec99905_10398_1_1126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_1126 e)

private theorem ec99905_10398_1_1156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_1126 e)

private theorem ec99905_10398_1_1158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_1126 e)

private theorem ec99905_10398_1_1159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1157 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1157 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1157 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1157 e)

private theorem ec99905_10398_1_1160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1157 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1157 e)

private theorem ec99905_10398_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) ec99905_10398_1_9 (ec99905_10398_1_636 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_99 (ec99905_10398_1_734 e) ec99905_10398_1_9 (ec99905_10398_1_88 e) (ec99905_10398_1_636 e) (ec99905_10398_1_797 e)

private theorem ec99905_10398_1_1244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_1227 e)

private theorem ec99905_10398_1_1245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_1227 e)

private theorem ec99905_10398_1_1246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_1227 e)

private theorem ec99905_10398_1_1247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) ec99905_10398_1_109 (ec99905_10398_1_1227 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_1227 e)

private theorem ec99905_10398_1_1250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1242 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1242 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1242 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1242 e)

private theorem ec99905_10398_1_1251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1242 e)

private theorem ec99905_10398_1_1260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)

private theorem ec99905_10398_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_1268 e))) (ec99905_10398_1_1268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_10398_1_1268 e)).2

private theorem ec99905_10398_1_1340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) ec99905_10398_1_2 (ec99905_10398_1_542 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) ec99905_10398_1_2 (ec99905_10398_1_748 e) (ec99905_10398_1_542 e) (ec99905_10398_1_1015 e)

private theorem ec99905_10398_1_1366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) ec99905_10398_1_63 (ec99905_10398_1_684 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1047 e ec99905_10398_1_63 (ec99905_10398_1_659 e) (ec99905_10398_1_684 e) (ec99905_10398_1_1050 e)

private theorem ec99905_10398_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) ec99905_10398_1_109 (ec99905_10398_1_1423 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_1423 e)

private theorem ec99905_10398_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_1423 e)

private theorem ec99905_10398_1_1430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_1423 e)

private theorem ec99905_10398_1_1431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_1423 e)

private theorem ec99905_10398_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1432 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1432 e)

private theorem ec99905_10398_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1432 e)

private theorem ec99905_10398_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) ec99905_10398_1_63 (ec99905_10398_1_839 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1156 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_839 e) (ec99905_10398_1_1153 e)

private theorem ec99905_10398_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1024 e) ec99905_10398_1_19 (ec99905_10398_1_562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1047 e ec99905_10398_1_19 (ec99905_10398_1_143 e) (ec99905_10398_1_562 e) (ec99905_10398_1_1366 e)

private theorem ec99905_10398_1_1454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) ec99905_10398_1_63 (ec99905_10398_1_967 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1246 e ec99905_10398_1_63 (ec99905_10398_1_952 e) (ec99905_10398_1_967 e) (ec99905_10398_1_1247 e)

private theorem ec99905_10398_1_1467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1126 e) ec99905_10398_1_19 (ec99905_10398_1_629 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1156 e ec99905_10398_1_19 ec99905_10398_1_396 (ec99905_10398_1_629 e) (ec99905_10398_1_1436 e)

private theorem ec99905_10398_1_1485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1227 e) ec99905_10398_1_19 ec99905_10398_1_473 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1246 e ec99905_10398_1_19 (ec99905_10398_1_748 e) ec99905_10398_1_473 (ec99905_10398_1_1454 e)

private theorem ec99905_10398_1_1506 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_396 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 24) ec99905_10398_1_69 ec99905_10398_1_616 (Nat.add ec99905_10398_1_297 ec99905_10398_1_407) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_396 (nat_lit 0) ec99905_10398_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_10398_1_676) (ec99905_10398_1_674 ec99905_10398_1_9 ec99905_10398_1_396 ec99905_10398_1_266 ec99905_10398_1_677) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_10398_1_676 ec99905_10398_1_297 ec99905_10398_1_407 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_10398_1_676 ec99905_10398_1_200 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_10398_1_676 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_10398_1_676) (ec99905_10398_1_679 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec99905_10398_1_1103) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec99905_10398_1_676 ec99905_10398_1_147 ec99905_10398_1_396 ec99905_10398_1_223 ec99905_10398_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_10398_1_676 ec99905_10398_1_86 ec99905_10398_1_107 (nat_lit 5) (ec99905_10398_1_674 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) ec99905_10398_1_1103)) (ec99905_10398_1_679 ec99905_10398_1_9 ec99905_10398_1_396 ec99905_10398_1_266 ec99905_10398_1_677) ec99905_10398_1_566))

private theorem ec99905_10398_1_1507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) ec99905_10398_1_63 (ec99905_10398_1_1392 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1429 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_1392 e) (ec99905_10398_1_1427 e)

private theorem ec99905_10398_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_654 (ec99905_10398_1_1563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_1423 e) ec99905_10398_1_19 (ec99905_10398_1_1297 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1429 e ec99905_10398_1_19 (ec99905_10398_1_1118 e) (ec99905_10398_1_1297 e) (ec99905_10398_1_1507 e)

private theorem ec99905_10398_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_641 (ec99905_10398_1_1562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e)

private theorem ec99905_10398_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_611 (ec99905_10398_1_1558 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e)

private theorem ec99905_10398_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add (nat_lit 0) ec99905_10398_1_331) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1432 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_819 e) (nat_lit 0) ec99905_10398_1_331 (ec99905_10398_1_1434 e) (ec99905_10398_1_1431 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_1392 e) (ec99905_10398_1_1427 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_819 e) (ec99905_10398_1_217 (ec99905_10398_1_1126 e) ec99905_10398_1_849 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_819 e) (nat_lit 0) ec99905_10398_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_1157 e)) (ec99905_10398_1_1152 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_839 e) (ec99905_10398_1_1153 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1159 e ec99905_10398_1_272 ec99905_10398_1_746 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1157 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_592 e) (nat_lit 0) ec99905_10398_1_204 (ec99905_10398_1_1160 e) (ec99905_10398_1_1158 e (nat_lit 1) (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1467 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 24) ec99905_10398_1_69 (ec99905_10398_1_734 e) (Nat.add ec99905_10398_1_339 ec99905_10398_1_406) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_592 e) (nat_lit 0) ec99905_10398_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_794 e)) (ec99905_10398_1_793 e (nat_lit 1) (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec99905_10398_1_1216 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_794 e) ec99905_10398_1_339 ec99905_10398_1_406 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_794 e) ec99905_10398_1_237 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_794 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_88 e) (nat_lit 0) ec99905_10398_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_794 e)) (ec99905_10398_1_801 e ec99905_10398_1_9 (ec99905_10398_1_88 e) (ec99905_10398_1_636 e) (ec99905_10398_1_797 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_23 e)).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_794 e) (ec99905_10398_1_164 e) (ec99905_10398_1_592 e) ec99905_10398_1_273 ec99905_10398_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_794 e) (ec99905_10398_1_88 e) ec99905_10398_1_177 (nat_lit 5) (ec99905_10398_1_793 e ec99905_10398_1_9 (ec99905_10398_1_88 e) (ec99905_10398_1_636 e) (ec99905_10398_1_797 e))) (ec99905_10398_1_801 e (nat_lit 1) (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec99905_10398_1_1216 e)) (ec99905_10398_1_941 e))))) (ec99905_10398_1_1159 e ec99905_10398_1_336 ec99905_10398_1_625 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1157 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_396 (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1160 e) (ec99905_10398_1_1158 e ec99905_10398_1_19 ec99905_10398_1_396 (ec99905_10398_1_629 e) (ec99905_10398_1_1436 e)) ec99905_10398_1_1506) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1157 e) (ec99905_10398_1_772 e) (ec99905_10398_1_819 e) ec99905_10398_1_425 ec99905_10398_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1157 e) (ec99905_10398_1_592 e) ec99905_10398_1_396 ec99905_10398_1_211 ec99905_10398_1_236 (ec99905_10398_1_1152 e (nat_lit 1) (ec99905_10398_1_592 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1467 e)) (ec99905_10398_1_1152 e ec99905_10398_1_19 ec99905_10398_1_396 (ec99905_10398_1_629 e) (ec99905_10398_1_1436 e))) (ec99905_10398_1_1158 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_839 e) (ec99905_10398_1_1153 e)) (ec99905_10398_1_776 e))))))

private theorem ec99905_10398_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_952 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_217 (ec99905_10398_1_1227 e) (ec99905_10398_1_340 ec99905_10398_1_732) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_952 e) (nat_lit 0) ec99905_10398_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_1242 e)) (ec99905_10398_1_1245 e ec99905_10398_1_63 (ec99905_10398_1_952 e) (ec99905_10398_1_967 e) (ec99905_10398_1_1247 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1250 e ec99905_10398_1_336 ec99905_10398_1_732 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1242 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_748 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1251 e) (ec99905_10398_1_1244 e ec99905_10398_1_19 (ec99905_10398_1_748 e) ec99905_10398_1_473 (ec99905_10398_1_1454 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 32) ec99905_10398_1_57 (ec99905_10398_1_987 e) (Nat.add ec99905_10398_1_298 ec99905_10398_1_398) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_748 e) (nat_lit 0) (ec99905_10398_1_89 ec99905_10398_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_1021 e)) (ec99905_10398_1_1016 e ec99905_10398_1_2 (ec99905_10398_1_748 e) (ec99905_10398_1_542 e) (ec99905_10398_1_1015 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1021 e) ec99905_10398_1_298 ec99905_10398_1_398 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1021 e) ec99905_10398_1_197 Bool.false (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1021 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_440 e) (nat_lit 0) ec99905_10398_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1021 e)) (ec99905_10398_1_1018 e (nat_lit 1) (ec99905_10398_1_440 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10398_1_1340 e)) (ec99905_10398_1_122 e ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 100))).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1021 e) (ec99905_10398_1_489 e) (ec99905_10398_1_748 e) ec99905_10398_1_206 ec99905_10398_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1021 e) (ec99905_10398_1_440 e) ec99905_10398_1_104 (nat_lit 7) (ec99905_10398_1_1016 e (nat_lit 1) (ec99905_10398_1_440 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_10398_1_1340 e))) (ec99905_10398_1_1018 e ec99905_10398_1_2 (ec99905_10398_1_748 e) (ec99905_10398_1_542 e) (ec99905_10398_1_1015 e)) (ec99905_10398_1_1122 e))))) (ec99905_10398_1_1250 e ec99905_10398_1_272 ec99905_10398_1_615 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1242 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_396 (nat_lit 0) ec99905_10398_1_204 (ec99905_10398_1_1251 e) (ec99905_10398_1_1244 e (nat_lit 1) ec99905_10398_1_396 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1485 e)) ec99905_10398_1_1506) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1242 e) (ec99905_10398_1_919 e) (ec99905_10398_1_952 e) ec99905_10398_1_421 ec99905_10398_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1242 e) (ec99905_10398_1_748 e) ec99905_10398_1_396 ec99905_10398_1_236 ec99905_10398_1_211 (ec99905_10398_1_1245 e ec99905_10398_1_19 (ec99905_10398_1_748 e) ec99905_10398_1_473 (ec99905_10398_1_1454 e)) (ec99905_10398_1_1245 e (nat_lit 1) ec99905_10398_1_396 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1485 e))) (ec99905_10398_1_1244 e ec99905_10398_1_63 (ec99905_10398_1_952 e) (ec99905_10398_1_967 e) (ec99905_10398_1_1247 e)) (ec99905_10398_1_914 e))))

private theorem ec99905_10398_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) ec99905_10398_1_614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add ec99905_10398_1_346 ec99905_10398_1_614) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1435 e ec99905_10398_1_346 ec99905_10398_1_614 Bool.false Bool.false (ec99905_10398_1_1623 e)

private theorem ec99905_10398_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_598 (ec99905_10398_1_1554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_659 e) (ec99905_10398_1_952 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_10398_1_659 e) (ec99905_10398_1_952 e)).1 (ec99905_10398_1_217 (ec99905_10398_1_1024 e) ec99905_10398_1_849 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_659 e) (nat_lit 0) ec99905_10398_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_1046 e)) (ec99905_10398_1_1048 e ec99905_10398_1_63 (ec99905_10398_1_659 e) (ec99905_10398_1_684 e) (ec99905_10398_1_1050 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1053 e ec99905_10398_1_272 ec99905_10398_1_746 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1046 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_481 e) (nat_lit 0) ec99905_10398_1_204 (ec99905_10398_1_1055 e) (ec99905_10398_1_1049 e (nat_lit 1) (ec99905_10398_1_481 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1441 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_10398_1_143 e) ec99905_10398_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 1))).1) (ec99905_10398_1_1053 e ec99905_10398_1_336 ec99905_10398_1_625 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1046 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_143 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1055 e) (ec99905_10398_1_1049 e ec99905_10398_1_19 (ec99905_10398_1_143 e) (ec99905_10398_1_562 e) (ec99905_10398_1_1366 e)) (ec99905_10398_1_908 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1046 e) (ec99905_10398_1_605 e) (ec99905_10398_1_659 e) ec99905_10398_1_425 ec99905_10398_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1046 e) (ec99905_10398_1_481 e) (ec99905_10398_1_143 e) ec99905_10398_1_211 ec99905_10398_1_236 (ec99905_10398_1_1048 e (nat_lit 1) (ec99905_10398_1_481 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1441 e)) (ec99905_10398_1_1048 e ec99905_10398_1_19 (ec99905_10398_1_143 e) (ec99905_10398_1_562 e) (ec99905_10398_1_1366 e))) (ec99905_10398_1_1049 e ec99905_10398_1_63 (ec99905_10398_1_659 e) (ec99905_10398_1_684 e) (ec99905_10398_1_1050 e)) (ec99905_10398_1_608 e))))) (ec99905_10398_1_1627 e)

private theorem ec99905_10398_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_574 (ec99905_10398_1_1537 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add (nat_lit 0) ec99905_10398_1_242) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1432 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1118 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1434 e) (ec99905_10398_1_1431 e ec99905_10398_1_19 (ec99905_10398_1_1118 e) (ec99905_10398_1_1297 e) (ec99905_10398_1_1507 e)) (ec99905_10398_1_1675 e ec_h0)

private theorem ec99905_10398_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add ec99905_10398_1_346 ec99905_10398_1_614) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1630 e (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1432 e) (ec99905_10398_1_1259 e) (ec99905_10398_1_1268 e) ec99905_10398_1_499 ec99905_10398_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1432 e) (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e) ec99905_10398_1_236 ec99905_10398_1_316 (ec99905_10398_1_1430 e ec99905_10398_1_19 (ec99905_10398_1_1118 e) (ec99905_10398_1_1297 e) (ec99905_10398_1_1507 e)) (ec99905_10398_1_1430 e ec99905_10398_1_63 (ec99905_10398_1_819 e) (ec99905_10398_1_1392 e) (ec99905_10398_1_1427 e))) (ec99905_10398_1_1431 e (nat_lit 1) (ec99905_10398_1_1268 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1582 e)) (ec99905_10398_1_1260 e))

private theorem ec99905_10398_1_1703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) ec99905_10398_1_758 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add ec99905_10398_1_336 ec99905_10398_1_758) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1435 e ec99905_10398_1_336 ec99905_10398_1_758 Bool.true Bool.false (ec99905_10398_1_1695 e ec_h0)

private theorem ec99905_10398_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_547 (ec99905_10398_1_1513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_536 (ec99905_10398_1_1505 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_504 (ec99905_10398_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_453 (ec99905_10398_1_1498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_431 (ec99905_10398_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_394 (ec99905_10398_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_371 (ec99905_10398_1_1448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1432 e) (Nat.add ec99905_10398_1_336 ec99905_10398_1_758) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1703 e ec_h0 (ec99905_10398_1_1702 e)

private theorem ec99905_10398_1_1887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1293 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_353) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_353 (ec99905_10398_1_1347 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_334 (ec99905_10398_1_1324 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e) (ec99905_10398_1_1888 e)

private theorem ec99905_10398_1_1917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_217 (ec99905_10398_1_1423 e) ec99905_10398_1_879 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1268 e) (nat_lit 0) ec99905_10398_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_1432 e)) (ec99905_10398_1_1430 e (nat_lit 1) (ec99905_10398_1_1268 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1582 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1884 e ec_h0)

private theorem ec99905_10398_1_1923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_10398_1_1268 e) (ec99905_10398_1_1293 e) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1293 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1268 e) (ec99905_10398_1_1293 e) (ec99905_10398_1_1917 e ec_h0)

private theorem ec99905_10398_1_1931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1293 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1923 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_10398_1_1293 e) (ec99905_10398_1_1268 e) (ec99905_10398_1_1281 e))

private theorem ec99905_10398_1_1933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1293 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1293 e) (ec99905_10398_1_1931 e ec_h0)

private theorem ec99905_10398_1_1936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1068 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_238) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e) (ec99905_10398_1_1910 e)

private theorem ec99905_10398_1_1940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1063 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1276 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec99905_10398_1_1063 e) (ec99905_10398_1_1276 e) h (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_1060 e)).1 (ec99905_10398_1_1933 e ec_h0)

private theorem ec99905_10398_1_1959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1293 e) ec99905_10398_1_792 → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (ec99905_10398_1_1293 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_767 ec99905_10398_1_792) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1567 e) (ec99905_10398_1_1068 e) (ec99905_10398_1_1293 e) ec99905_10398_1_767 ec99905_10398_1_792 (ec99905_10398_1_1936 e)

private theorem ec99905_10398_1_2098 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (ec99905_10398_1_1293 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_767 ec99905_10398_1_792) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1959 e (ec99905_10398_1_1887 e)

private theorem ec99905_10398_1_2174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_767 ec99905_10398_1_792) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) ↦ ec99905_10398_1_2098 e (ec99905_10398_1_1940 e ec_h0 h)

private theorem ec99905_10398_1_2175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1064) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1064 Bool.false (nat_lit 63) (ec99905_10398_1_2174 e ec_h0 h)

private theorem ec99905_10398_1_2176_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1151 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1075 ec99905_10398_1_1151) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1075 ec99905_10398_1_1151 Bool.false Bool.true (ec99905_10398_1_2175 e ec_h0 h)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2176_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2176_s841_oai
