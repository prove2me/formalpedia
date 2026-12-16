-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:41:02.486567+00:00
-- url     : https://prove2.me/submissions/3f77e010-1b73-413f-9d72-f3e51a2a7f3c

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
import Definitions.hex_47.hex_c1.Def_OAIQ841OZ016
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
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
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841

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

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9818_1_4 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec99905_9818_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_4 e ec_h0).2

private theorem ec99905_9818_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_6 e ec_h0).1

private theorem ec99905_9818_1_17 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_14 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (ec99905_9818_1_14 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9818_1_14 e)

private theorem ec99905_9818_1_27 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_2 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 (ec99905_9818_1_2 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_9818_1_6 e ec_h0).2

private theorem ec99905_9818_1_28 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_14 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_14 e) → @LE.le Real Real.instLE (ec99905_9818_1_14 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9818_1_14 e) ec99905_9818_1_9) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_17 e ec99905_9818_1_9 ((by decide +kernel))).2

private theorem ec99905_9818_1_34 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9818_1_32)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9818_1_32)) ec99905_9818_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_9818_1_32

private theorem ec99905_9818_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9818_1_37 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9818_1_37 e))) (ec99905_9818_1_37 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_9818_1_37 e)

private theorem ec99905_9818_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9818_1_37 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_41 e).1

private theorem ec99905_9818_1_51 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LT.lt Real Real.instLT (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)

private theorem ec99905_9818_1_55 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_38 e) → @LE.le Real Real.instLE (ec99905_9818_1_38 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9818_1_2 e) → @LE.le Real Real.instLE (ec99905_9818_1_2 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_38 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9818_1_2 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9818_1_51 e).2.2.2.2

private theorem ec99905_9818_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9818_1_38 e) (ec99905_9818_1_2 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9818_1_51 e).1 ((ec99905_9818_1_28 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_42 e) (ec99905_9818_1_14 e) (ec99905_9818_1_43 e) (ec99905_9818_1_7 e ec_h0))) (ec99905_9818_1_27 e ec_h0)

private theorem ec99905_9818_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9818_1_49 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_49 (ec99905_9818_1_135 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26731083214500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26731083214500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26731083214500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)

private theorem ec99905_9818_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_9818_1_141 e)

private theorem ec99905_9818_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_46 (ec99905_9818_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e)

private theorem ec99905_9818_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) (ec99905_9818_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 ec99905_9818_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_140 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e)

private theorem ec99905_9818_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_39 (ec99905_9818_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e)

private theorem ec99905_9818_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_35 (ec99905_9818_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e)

private theorem ec99905_9818_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_31 (ec99905_9818_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)

private theorem ec99905_9818_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_29 (ec99905_9818_1_126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e)

private theorem ec99905_9818_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_26 (ec99905_9818_1_125 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e)

private theorem ec99905_9818_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_25 (ec99905_9818_1_121 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)

private theorem ec99905_9818_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_23 (ec99905_9818_1_118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e)

private theorem ec99905_9818_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_21 (ec99905_9818_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)

private theorem ec99905_9818_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_15 ec99905_9818_1_93 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e)

private theorem ec99905_9818_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_10 ec99905_9818_1_72 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e)

private theorem ec99905_9818_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) ec99905_9818_1_3 ec99905_9818_1_22 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_138 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e)

private theorem ec99905_9818_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e)) ec99905_9818_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9818_1_49 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_140 e (nat_lit 1) ec99905_9818_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26731083214500)) (ec99905_9818_1_164 e)

private theorem ec99905_9818_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9818_1_48 e) (ec99905_9818_1_18 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_69 ec99905_9818_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_148 e (ec99905_9818_1_48 e) (ec99905_9818_1_18 e) ec99905_9818_1_69 ec99905_9818_1_88 (ec99905_9818_1_137 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e)) (ec99905_9818_1_153 e)

private theorem ec99905_9818_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) (Nat.add ec99905_9818_1_82 ec99905_9818_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_145 e (ec99905_9818_1_47 e) (ec99905_9818_1_11 e) ec99905_9818_1_82 ec99905_9818_1_77 (ec99905_9818_1_140 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)) (ec99905_9818_1_140 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e))

private theorem ec99905_9818_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9818_1_13) (Nat.mul (nat_lit 1048576) ec99905_9818_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_147 e ec99905_9818_1_13 ec99905_9818_1_54 (nat_lit 1048576) (ec99905_9818_1_165 e)

private theorem ec99905_9818_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13)) (Nat.mul (nat_lit 100) ec99905_9818_1_53) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_142 e ec99905_9818_1_13 ec99905_9818_1_53 (nat_lit 100) (ec99905_9818_1_137 e (nat_lit 1) ec99905_9818_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26731083214500)) (ec99905_9818_1_164 e))

private theorem ec99905_9818_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_69 ec99905_9818_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_166 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_9818_1_42 e) (ec99905_9818_1_14 e) (ec99905_9818_1_7 e ec_h0) (ec99905_9818_1_43 e))

private theorem ec99905_9818_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add (nat_lit 0) ec99905_9818_1_54) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9818_1_13 (nat_lit 0) ec99905_9818_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_9818_1_141 e)) (ec99905_9818_1_165 e)

private theorem ec99905_9818_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add (nat_lit 0) ec99905_9818_1_54) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_171 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_9818_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) ec99905_9818_1_32 ec99905_9818_1_62 → @Eq Real ec99905_9818_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) ec99905_9818_1_32 ec99905_9818_1_59 ec99905_9818_1_62 (ec99905_9818_1_169 e)

private theorem ec99905_9818_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_105) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_150 e ec99905_9818_1_105 Bool.false (nat_lit 989) (ec99905_9818_1_170 e ec_h0)

private theorem ec99905_9818_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 6487025909759)) ec99905_9818_1_58) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_58 Bool.true (nat_lit 6487025909759) (ec99905_9818_1_172 e)

private theorem ec99905_9818_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_116 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_107 ec99905_9818_1_116) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_107 ec99905_9818_1_116 Bool.false Bool.true (ec99905_9818_1_174 e ec_h0)

private theorem ec99905_9818_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_97 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_65 ec99905_9818_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_65 ec99905_9818_1_97 Bool.true Bool.false (ec99905_9818_1_175 e)

private theorem ec99905_9818_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_9818_1_36 (ec99905_9818_1_20 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_60 ec99905_9818_1_87) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_148 e ec99905_9818_1_36 (ec99905_9818_1_20 e) ec99905_9818_1_60 ec99905_9818_1_87 (ec99905_9818_1_137 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e)) (ec99905_9818_1_140 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e))

private theorem ec99905_9818_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_60 ec99905_9818_1_87) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_178 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_9818_1_33 (ec99905_9818_1_12 e) (ec99905_9818_1_4 e ec_h0).1 ec99905_9818_1_34.1)

private theorem ec99905_9818_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9818_1_67 e) (ec99905_9818_1_68 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_74 ec99905_9818_1_80) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e (ec99905_9818_1_67 e) (ec99905_9818_1_68 e) ec99905_9818_1_74 ec99905_9818_1_80 (ec99905_9818_1_137 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e)) (ec99905_9818_1_140 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e))

private theorem ec99905_9818_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e))) (Nat.add ec99905_9818_1_76 ec99905_9818_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_9818_1_141 e) (ec99905_9818_1_44 e) (ec99905_9818_1_11 e) ec99905_9818_1_76 ec99905_9818_1_78 (ec99905_9818_1_137 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)) (ec99905_9818_1_137 e ec99905_9818_1_26 (ec99905_9818_1_11 e) (ec99905_9818_1_125 e) (ec99905_9818_1_157 e))

private theorem ec99905_9818_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_101) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_150 e ec99905_9818_1_101 Bool.false (nat_lit 64880639999) (ec99905_9818_1_179 e ec_h0)

private theorem ec99905_9818_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (ec99905_9818_1_67 e) ec99905_9818_1_73 → @Eq Real (ec99905_9818_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) (ec99905_9818_1_67 e) ec99905_9818_1_102 ec99905_9818_1_73 (ec99905_9818_1_181 e)

private theorem ec99905_9818_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_79 ec99905_9818_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_146 e (ec99905_9818_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_47 e) (ec99905_9818_1_11 e)) ec99905_9818_1_79 ec99905_9818_1_106 (ec99905_9818_1_137 e ec99905_9818_1_29 (ec99905_9818_1_68 e) (ec99905_9818_1_126 e) (ec99905_9818_1_156 e)) (ec99905_9818_1_167 e)

private theorem ec99905_9818_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_48 e) (ec99905_9818_1_37 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_71 ec99905_9818_1_66) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e (ec99905_9818_1_37 e) (ec99905_9818_1_48 e) ec99905_9818_1_71 ec99905_9818_1_66 (ec99905_9818_1_137 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)) (ec99905_9818_1_140 e ec99905_9818_1_15 (ec99905_9818_1_48 e) ec99905_9818_1_93 (ec99905_9818_1_161 e))

private theorem ec99905_9818_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_71 ec99905_9818_1_66) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_185 e (ec99905_9818_1_41 e).2

private theorem ec99905_9818_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_99) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_99 Bool.false (nat_lit 989) (ec99905_9818_1_186 e)

private theorem ec99905_9818_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_120 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_100 ec99905_9818_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_100 ec99905_9818_1_120 Bool.false Bool.false (ec99905_9818_1_187 e)

private theorem ec99905_9818_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9818_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) (Nat.add ec99905_9818_1_70 ec99905_9818_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_145 e (ec99905_9818_1_37 e) ec99905_9818_1_19 ec99905_9818_1_70 ec99905_9818_1_56 (ec99905_9818_1_140 e ec99905_9818_1_21 (ec99905_9818_1_37 e) (ec99905_9818_1_109 e) (ec99905_9818_1_160 e)) (ec99905_9818_1_168 e)

private theorem ec99905_9818_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9818_1_36 ec99905_9818_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_63 ec99905_9818_1_57) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_149 e ec99905_9818_1_32 ec99905_9818_1_36 ec99905_9818_1_63 ec99905_9818_1_57 (ec99905_9818_1_137 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e)) (ec99905_9818_1_140 e ec99905_9818_1_3 ec99905_9818_1_36 ec99905_9818_1_22 (ec99905_9818_1_163 e))

private theorem ec99905_9818_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_63 ec99905_9818_1_57) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_190 e ec99905_9818_1_34.2

private theorem ec99905_9818_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_95) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_95 Bool.false (nat_lit 64880639999) (ec99905_9818_1_191 e)

private theorem ec99905_9818_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9818_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9818_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_173 e (ec99905_9818_1_140 e ec99905_9818_1_10 ec99905_9818_1_32 ec99905_9818_1_72 (ec99905_9818_1_162 e))

private theorem ec99905_9818_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_59 ec99905_9818_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_193 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_9818_1_32 ec99905_9818_1_13 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))

private theorem ec99905_9818_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9818_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_44 e) (ec99905_9818_1_11 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_183 e (ec99905_9818_1_140 e ec99905_9818_1_23 (ec99905_9818_1_67 e) (ec99905_9818_1_118 e) (ec99905_9818_1_159 e))

private theorem ec99905_9818_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 64880639999)) ec99905_9818_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_94 Bool.false (nat_lit 64880639999) (ec99905_9818_1_194 e)

private theorem ec99905_9818_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_111 ec99905_9818_1_104) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_111 ec99905_9818_1_104 Bool.false Bool.false (ec99905_9818_1_146 e (ec99905_9818_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9818_1_18 e)) ec99905_9818_1_81 ec99905_9818_1_92 (ec99905_9818_1_137 e ec99905_9818_1_31 (ec99905_9818_1_47 e) (ec99905_9818_1_130 e) (ec99905_9818_1_155 e)) (ec99905_9818_1_147 e (ec99905_9818_1_18 e) ec99905_9818_1_88 (nat_lit 10) (ec99905_9818_1_153 e)) (ec99905_9818_1_17 e ec99905_9818_1_8 ((by decide +kernel))).2.2.1) (ec99905_9818_1_182 e ec_h0)

private theorem ec99905_9818_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_102 ec99905_9818_1_73) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_195 e ((ec99905_9818_1_55 e).2.2.2.2.2.2.1 (ec99905_9818_1_115 e ec_h0))

private theorem ec99905_9818_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_113 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_96 ec99905_9818_1_113) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_143 e ec99905_9818_1_96 ec99905_9818_1_113 Bool.false Bool.false (ec99905_9818_1_196 e)

private theorem ec99905_9818_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_117 ec99905_9818_1_119) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_117 ec99905_9818_1_119 Bool.false Bool.false (ec99905_9818_1_198 e ec_h0)

private theorem ec99905_9818_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9818_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_86 ec99905_9818_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_144 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9818_1_45 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9818_1_37 e) ec99905_9818_1_19) ec99905_9818_1_86 ec99905_9818_1_98 (ec99905_9818_1_142 e (ec99905_9818_1_45 e) ec99905_9818_1_83 (nat_lit 65536) (ec99905_9818_1_137 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e))) (ec99905_9818_1_189 e)

private theorem ec99905_9818_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_86 ec99905_9818_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_201 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_9818_1_37 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_9818_1_12 e) ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec99905_9818_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.mul (Nat.succ (nat_lit 989)) ec99905_9818_1_114) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_150 e ec99905_9818_1_114 Bool.true (nat_lit 989) (ec99905_9818_1_202 e)

private theorem ec99905_9818_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_96 ec99905_9818_1_113) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_199 e (ec99905_9818_1_150 e ec99905_9818_1_112 Bool.false (nat_lit 64880639) (ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9818_1_20 e)) (ec99905_9818_1_45 e) ec99905_9818_1_89 ec99905_9818_1_84 (ec99905_9818_1_142 e (ec99905_9818_1_20 e) ec99905_9818_1_85 (nat_lit 1000) (ec99905_9818_1_137 e ec99905_9818_1_39 (ec99905_9818_1_20 e) (ec99905_9818_1_132 e) (ec99905_9818_1_152 e))) (ec99905_9818_1_140 e ec99905_9818_1_35 (ec99905_9818_1_45 e) (ec99905_9818_1_131 e) (ec99905_9818_1_154 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9818_1_12 e) ec99905_9818_1_9 ((by decide +kernel))).2.2.1))

private theorem ec99905_9818_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_108 ec99905_9818_1_123) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_108 ec99905_9818_1_123 Bool.false Bool.false (ec99905_9818_1_149 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9818_1_18 e)) (ec99905_9818_1_44 e) ec99905_9818_1_91 ec99905_9818_1_75 (ec99905_9818_1_142 e (ec99905_9818_1_18 e) ec99905_9818_1_90 (nat_lit 1000) (ec99905_9818_1_137 e ec99905_9818_1_46 (ec99905_9818_1_18 e) (ec99905_9818_1_133 e) (ec99905_9818_1_139 e))) (ec99905_9818_1_140 e ec99905_9818_1_25 (ec99905_9818_1_44 e) (ec99905_9818_1_121 e) (ec99905_9818_1_158 e)) (ec99905_9818_1_28 e).2.1) (ec99905_9818_1_197 e ec_h0)

private theorem ec99905_9818_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_65 ec99905_9818_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_177 e (ec99905_9818_1_192 e)

private theorem ec99905_9818_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_136 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_129 ec99905_9818_1_136) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_129 ec99905_9818_1_136 Bool.false Bool.true (ec99905_9818_1_205 e ec_h0)

private theorem ec99905_9818_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_107 ec99905_9818_1_116) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_176 e ec_h0 (ec99905_9818_1_203 e)

private theorem ec99905_9818_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) ec99905_9818_1_128 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_124 ec99905_9818_1_128) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9818_1_143 e ec99905_9818_1_124 ec99905_9818_1_128 Bool.true Bool.false (ec99905_9818_1_208 e ec_h0)

private theorem ec99905_9818_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9818_1_141 e) (Nat.add ec99905_9818_1_100 ec99905_9818_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9818_1_188 e (ec99905_9818_1_204 e)

private theorem ec99905_9818_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) → @LT.lt Real Real.instLT (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_9818_1_64 e) (ec99905_9818_1_61 e) h

private theorem ec99905_9818_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 26731083214500) ec99905_9818_1_49 (ec99905_9818_1_135 e) (Nat.add ec99905_9818_1_134 ec99905_9818_1_151) (ec99905_9818_1_143 e ec99905_9818_1_134 ec99905_9818_1_151 Bool.true Bool.true (ec99905_9818_1_143 e ec99905_9818_1_122 ec99905_9818_1_127 Bool.true Bool.false (ec99905_9818_1_143 e ec99905_9818_1_103 ec99905_9818_1_110 Bool.true Bool.true (ec99905_9818_1_180 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) (ec99905_9818_1_211 e h) (ec99905_9818_1_115 e ec_h0))) (ec99905_9818_1_206 e)) (ec99905_9818_1_210 e)) (ec99905_9818_1_207 e ec_h0 (ec99905_9818_1_209 e ec_h0 (ec99905_9818_1_200 e ec_h0 (ec99905_9818_1_184 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_9818_1_40 e) (ec99905_9818_1_2 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_61 e) (ec99905_9818_1_64 e) ((ec99905_9818_1_55 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_9818_1_14 e) ec99905_9818_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9818_1_2 e) (ec99905_9818_1_27 e ec_h0))) (ec99905_9818_1_211 e h)))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_le_goodPrec : e.quota ≤ e.goodPrec := by
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9818_1_64 e) (ec99905_9818_1_61 e)) (ec99905_9818_1_212 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

lemma charge_floor_s841_oai (hw : w.Valid) : e.quota ≤ w.H := e.quota_le_goodPrec.trans hw.H_ge

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor_s841_oai
