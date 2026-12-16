-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8209_1_2113_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:06:36.128485+00:00
-- url     : https://prove2.me/submissions/c9fa51a0-a778-45e0-bb99-43d6db4db082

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
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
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
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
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

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

end Scale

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

private theorem ec99905_8209_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec99905_8209_1_85 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_8209_1_87 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec99905_8209_1_85 (nat_lit 64)

private theorem ec99905_8209_1_103 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_108 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_8209_1_56 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s ec99905_8209_1_56 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_56) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_56 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_8209_1_56

private theorem ec99905_8209_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8209_1_98 e)

private theorem ec99905_8209_1_185 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_206 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_208 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_8209_1_140 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_225 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_8209_1_162 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_8209_1_162 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_8209_1_162

private theorem ec99905_8209_1_231 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_8209_1_140), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 s ec99905_8209_1_140 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_8209_1_140

private theorem ec99905_8209_1_304 :
    @LE.le Real Real.instLE ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_8209_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_168 e ec99905_8209_1_59 ((by decide +kernel))).2

private theorem ec99905_8209_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_58)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8209_1_98 e) → @LE.le Real Real.instLE (ec99905_8209_1_98 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_58) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_168 e ec99905_8209_1_58 ((by decide +kernel))).2

private theorem ec99905_8209_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_377 e).2.1

private theorem ec99905_8209_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8209_1_98 e) ec99905_8209_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8209_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_376 e).2.1

private theorem ec99905_8209_1_438 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8209_1_424)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8209_1_424)) ec99905_8209_1_424) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_8209_1_424

private theorem ec99905_8209_1_443 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8209_1_424)) ec99905_8209_1_424 :=
  ec99905_8209_1_438.2

private theorem ec99905_8209_1_444 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8209_1_424) :=
  ec99905_8209_1_438.1

private theorem ec99905_8209_1_625 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8209_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec99905_8209_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8209_1_411 ec99905_8209_1_86 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec99905_8209_1_635 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_8209_1_424) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_8209_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8209_1_424 ec99905_8209_1_86 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_8209_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_673 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_673 e))) (ec99905_8209_1_673 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_8209_1_673 e)

private theorem ec99905_8209_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8209_1_673 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_675 e).1

private theorem ec99905_8209_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8209_1_673 e))) (ec99905_8209_1_673 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8209_1_675 e).2

private theorem ec99905_8209_1_705 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 ec99905_8209_1_56 ec99905_8209_1_662 :=
  ec99905_8209_1_112 ec99905_8209_1_662

private theorem ec99905_8209_1_708 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_56 d) :=
  ec99905_8209_1_115 ec99905_8209_1_662

private theorem ec99905_8209_1_710 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_56 d) :=
  ec99905_8209_1_126 ec99905_8209_1_662

private theorem ec99905_8209_1_720 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_723 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_74 ec99905_8209_1_670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_726 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670

private theorem ec99905_8209_1_731 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_8209_1_722

private theorem ec99905_8209_1_736 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8209_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_8209_1_722

private theorem ec99905_8209_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8209_1_439) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_98 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_8209_1_439 (ec99905_8209_1_98 e) (ec99905_8209_1_1 e ec_h0) ec99905_8209_1_444

private theorem ec99905_8209_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_98 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_439 (ec99905_8209_1_98 e) ec99905_8209_1_444 (ec99905_8209_1_1 e ec_h0)

private theorem ec99905_8209_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_8209_1_678 e) ec99905_8209_1_411) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) ec99905_8209_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_8209_1_678 e) ec99905_8209_1_411

private theorem ec99905_8209_1_864 :
    @LE.le Real Real.instLE ec99905_8209_1_424 ec99905_8209_1_478 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8209_1_478 ec99905_8209_1_424 ec99905_8209_1_443

private theorem ec99905_8209_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) ec99905_8209_1_106 (ec99905_8209_1_828 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

private theorem ec99905_8209_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

private theorem ec99905_8209_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

private theorem ec99905_8209_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e)

private theorem ec99905_8209_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_123 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_123 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_123 (ec99905_8209_1_830 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e)

private theorem ec99905_8209_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_883 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_883 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_883 e)

private theorem ec99905_8209_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_889 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_889 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_889 e)

private theorem ec99905_8209_1_959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

private theorem ec99905_8209_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_135 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

private theorem ec99905_8209_1_961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) ec99905_8209_1_135 (ec99905_8209_1_923 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

private theorem ec99905_8209_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52690948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52690948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52690948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_135 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)

private theorem ec99905_8209_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_962 e)

private theorem ec99905_8209_1_1010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

private theorem ec99905_8209_1_1012 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) ec99905_8209_1_143 (ec99905_8209_1_965 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

private theorem ec99905_8209_1_1014 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_143 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

private theorem ec99905_8209_1_1015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322187665416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322187665416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322187665416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_143 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)

private theorem ec99905_8209_1_1018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1013 e)

private theorem ec99905_8209_1_1023 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1013 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1013 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1013 e)

private theorem ec99905_8209_1_1026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

private theorem ec99905_8209_1_1028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_142 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

private theorem ec99905_8209_1_1029 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 96469004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 96469004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 96469004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_142 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

private theorem ec99905_8209_1_1031 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) ec99905_8209_1_142 (ec99905_8209_1_980 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e)

private theorem ec99905_8209_1_1039 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1027 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1027 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1027 e)

private theorem ec99905_8209_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_962 e) ec99905_8209_1_86 ec99905_8209_1_213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_86) (Nat.mul n ec99905_8209_1_213) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_962 e) ec99905_8209_1_86 ec99905_8209_1_213

private theorem ec99905_8209_1_1047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_195 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

private theorem ec99905_8209_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

private theorem ec99905_8209_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_195 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

private theorem ec99905_8209_1_1057 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) ec99905_8209_1_195 (ec99905_8209_1_993 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)

private theorem ec99905_8209_1_1061 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1062 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1066 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1067 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1068 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1069 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1046 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1046 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_1046 e)

private theorem ec99905_8209_1_1076 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_8209_1_673 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec99905_8209_1_495 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8209_1_673 e) (ec99905_8209_1_495 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8209_1_149 (ec99905_8209_1_495 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2)))

private theorem ec99905_8209_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

private theorem ec99905_8209_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) ec99905_8209_1_125 (ec99905_8209_1_1083 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

private theorem ec99905_8209_1_1114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_125 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

private theorem ec99905_8209_1_1115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6322192121860) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6322192121860) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6322192121860) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_125 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)

private theorem ec99905_8209_1_1117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1116 e)

private theorem ec99905_8209_1_1121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1116 e)

private theorem ec99905_8209_1_1129 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_56 ec99905_8209_1_662 ec99905_8209_1_22 ec99905_8209_1_288 :=
  ec99905_8209_1_103 ec99905_8209_1_662 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705

private theorem ec99905_8209_1_1137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8209_1_678 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_8209_1_678 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_678 e) (ec99905_8209_1_681 e))

private theorem ec99905_8209_1_1139 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_45 ec99905_8209_1_250 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723

private theorem ec99905_8209_1_1148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) ec99905_8209_1_86 ec99905_8209_1_222 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_86) (Nat.mul n ec99905_8209_1_222) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_1116 e) ec99905_8209_1_86 ec99905_8209_1_222

private theorem ec99905_8209_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_140 (ec99905_8209_1_1167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_231 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_104 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

private theorem ec99905_8209_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_206 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_104 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

private theorem ec99905_8209_1_1190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

private theorem ec99905_8209_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_140 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_185 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_140 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_196 (ec99905_8209_1_1167 e)

private theorem ec99905_8209_1_1193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) ec99905_8209_1_104 (ec99905_8209_1_1170 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)

private theorem ec99905_8209_1_1195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1194 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1194 e)

private theorem ec99905_8209_1_1198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8209_1_1194 e)

private theorem ec99905_8209_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_66 (ec99905_8209_1_689 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_880 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e)

private theorem ec99905_8209_1_1256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) ec99905_8209_1_76 (ec99905_8209_1_527 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_878 e ec99905_8209_1_76 (ec99905_8209_1_546 e) (ec99905_8209_1_527 e) (ec99905_8209_1_877 e)

private theorem ec99905_8209_1_1339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) ec99905_8209_1_83 (ec99905_8209_1_697 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_959 e ec99905_8209_1_83 (ec99905_8209_1_495 e) (ec99905_8209_1_697 e) (ec99905_8209_1_961 e)

private theorem ec99905_8209_1_1360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) ec99905_8209_1_79 ec99905_8209_1_653 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1010 e ec99905_8209_1_79 (ec99905_8209_1_678 e) ec99905_8209_1_653 (ec99905_8209_1_1012 e)

private theorem ec99905_8209_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_8209_1_162 (ec99905_8209_1_152 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_225 ec99905_8209_1_478 (ec99905_8209_1_152 e) (ec99905_8209_1_225 ec99905_8209_1_424 ec99905_8209_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8209_1_424 ec99905_8209_1_162 ec99905_8209_1_635) ec99905_8209_1_864) (ec99905_8209_1_795 e ec_h0)

private theorem ec99905_8209_1_1362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) ec99905_8209_1_84 (ec99905_8209_1_811 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1026 e ec99905_8209_1_84 (ec99905_8209_1_495 e) (ec99905_8209_1_811 e) (ec99905_8209_1_1031 e)

private theorem ec99905_8209_1_1377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) ec99905_8209_1_40 ec99905_8209_1_251 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_878 e ec99905_8209_1_40 (ec99905_8209_1_152 e) ec99905_8209_1_251 (ec99905_8209_1_1256 e)

private theorem ec99905_8209_1_1381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) ec99905_8209_1_118 ec99905_8209_1_801 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1050 e ec99905_8209_1_118 (ec99905_8209_1_546 e) ec99905_8209_1_801 (ec99905_8209_1_1057 e)

private theorem ec99905_8209_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) ec99905_8209_1_7 (ec99905_8209_1_620 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_880 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e)

private theorem ec99905_8209_1_1395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) ec99905_8209_1_52 (ec99905_8209_1_822 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1111 e ec99905_8209_1_52 (ec99905_8209_1_694 e) (ec99905_8209_1_822 e) (ec99905_8209_1_1112 e)

private theorem ec99905_8209_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) ec99905_8209_1_5 ec99905_8209_1_254 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_959 e ec99905_8209_1_5 (ec99905_8209_1_563 e) ec99905_8209_1_254 (ec99905_8209_1_1339 e)

private theorem ec99905_8209_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) ec99905_8209_1_36 ec99905_8209_1_280 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1010 e ec99905_8209_1_36 ec99905_8209_1_411 ec99905_8209_1_280 (ec99905_8209_1_1360 e)

private theorem ec99905_8209_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) ec99905_8209_1_12 ec99905_8209_1_244 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1026 e ec99905_8209_1_12 (ec99905_8209_1_673 e) ec99905_8209_1_244 (ec99905_8209_1_1362 e)

private theorem ec99905_8209_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) ec99905_8209_1_62 ec99905_8209_1_529 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1050 e ec99905_8209_1_62 ec99905_8209_1_446 ec99905_8209_1_529 (ec99905_8209_1_1381 e)

private theorem ec99905_8209_1_1432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e)) (ec99905_8209_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_104 ec99905_8209_1_71) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1187 e ec99905_8209_1_71 (ec99905_8209_1_678 e) (ec99905_8209_1_1036 e) (ec99905_8209_1_1193 e)

private theorem ec99905_8209_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_56 (ec99905_8209_1_1038 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1188 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)

private theorem ec99905_8209_1_1434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) ec99905_8209_1_71 (ec99905_8209_1_1036 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1190 e ec99905_8209_1_71 (ec99905_8209_1_678 e) (ec99905_8209_1_1036 e) (ec99905_8209_1_1193 e)

private theorem ec99905_8209_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_135 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_963 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52690948)) (ec99905_8209_1_1399 e)

private theorem ec99905_8209_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_143 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1015 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322187665416)) (ec99905_8209_1_1407 e)

private theorem ec99905_8209_1_1445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) ec99905_8209_1_6 ec99905_8209_1_295 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1111 e ec99905_8209_1_6 (ec99905_8209_1_678 e) ec99905_8209_1_295 (ec99905_8209_1_1395 e)

private theorem ec99905_8209_1_1452 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) ec99905_8209_1_17 ec99905_8209_1_282 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1050 e ec99905_8209_1_17 ec99905_8209_1_151 ec99905_8209_1_282 (ec99905_8209_1_1428 e)

private theorem ec99905_8209_1_1463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_125 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1115 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322192121860)) (ec99905_8209_1_1445 e)

private theorem ec99905_8209_1_1464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e)) ec99905_8209_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_195 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1047 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_8209_1_1452 e)

private theorem ec99905_8209_1_1468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_8209_1_140 (ec99905_8209_1_1167 e) ec99905_8209_1_22 (ec99905_8209_1_921 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1188 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e)

private theorem ec99905_8209_1_1469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) ec99905_8209_1_31 (ec99905_8209_1_918 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1190 e ec99905_8209_1_31 ec99905_8209_1_411 (ec99905_8209_1_918 e) (ec99905_8209_1_1434 e)

private theorem ec99905_8209_1_1494 :
    @LT.lt Real Real.instLT ec99905_8209_1_515 ec99905_8209_1_174 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_8209_1_74 ec99905_8209_1_670 (Nat.add ec99905_8209_1_266 ec99905_8209_1_223) ec99905_8209_1_515 ec99905_8209_1_174 (Nat.mul (nat_lit 10) ec99905_8209_1_191) (Nat.mul (nat_lit 7) ec99905_8209_1_128) (ec99905_8209_1_731 ec99905_8209_1_446 ec99905_8209_1_191 (nat_lit 10) (ec99905_8209_1_726 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723)) (ec99905_8209_1_736 ec99905_8209_1_86 ec99905_8209_1_128 (nat_lit 7) (ec99905_8209_1_720 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8209_1_1139)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_8209_1_722 ec99905_8209_1_484 ec99905_8209_1_165 ec99905_8209_1_266 ec99905_8209_1_223 (ec99905_8209_1_736 ec99905_8209_1_446 ec99905_8209_1_199 (nat_lit 100) (ec99905_8209_1_720 ec99905_8209_1_45 ec99905_8209_1_446 ec99905_8209_1_250 ec99905_8209_1_723)) (ec99905_8209_1_731 ec99905_8209_1_86 ec99905_8209_1_131 (nat_lit 70) (ec99905_8209_1_726 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8209_1_1139)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec99905_8209_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

private theorem ec99905_8209_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

private theorem ec99905_8209_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23611832414348226074400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23611832414348226074400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23611832414348226074400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

private theorem ec99905_8209_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_738 (ec99905_8209_1_1529 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)

private theorem ec99905_8209_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8209_1_1532 e)

private theorem ec99905_8209_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) ec99905_8209_1_446 ec99905_8209_1_820 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8209_1_446) (Nat.mul n ec99905_8209_1_820) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1542 e ec99905_8209_1_446 ec99905_8209_1_820

private theorem ec99905_8209_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_8209_1_175 (ec99905_8209_1_563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 812) ec99905_8209_1_123 (ec99905_8209_1_830 e) (Nat.add ec99905_8209_1_618 ec99905_8209_1_564) ec99905_8209_1_175 (ec99905_8209_1_563 e) (Nat.mul (nat_lit 200) ec99905_8209_1_263) (ec99905_8209_1_176 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_889 e) ec99905_8209_1_86 ec99905_8209_1_263 (nat_lit 200) (ec99905_8209_1_887 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e))) (ec99905_8209_1_886 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec99905_8209_1_1385 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_889 e) ec99905_8209_1_618 ec99905_8209_1_564 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_889 e) ec99905_8209_1_588 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_889 e) ec99905_8209_1_162 (ec99905_8209_1_152 e) ec99905_8209_1_305 ec99905_8209_1_317 (ec99905_8209_1_894 e ec99905_8209_1_86 ec99905_8209_1_256 (nat_lit 100) (ec99905_8209_1_886 e ec99905_8209_1_7 ec99905_8209_1_86 (ec99905_8209_1_620 e) (ec99905_8209_1_1255 e))) (ec99905_8209_1_887 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e)) (ec99905_8209_1_1361 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8209_1_889 e) (ec99905_8209_1_233 e) (ec99905_8209_1_563 e) ec99905_8209_1_347 ec99905_8209_1_203 (ec99905_8209_1_894 e (ec99905_8209_1_152 e) ec99905_8209_1_332 (nat_lit 2) (ec99905_8209_1_886 e ec99905_8209_1_66 (ec99905_8209_1_152 e) (ec99905_8209_1_689 e) (ec99905_8209_1_892 e))) (ec99905_8209_1_887 e (nat_lit 1) (ec99905_8209_1_563 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec99905_8209_1_1385 e)) (ec99905_8209_1_402 e)))

private theorem ec99905_8209_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_734 (ec99905_8209_1_1526 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_734 (ec99905_8209_1_650 e) (ec99905_8209_1_1526 e) (ec99905_8209_1_1535 e)

private theorem ec99905_8209_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_885 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_208 (ec99905_8209_1_1167 e) (Nat.add ec99905_8209_1_359 ec99905_8209_1_758) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_885 e) (nat_lit 0) ec99905_8209_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8209_1_1194 e)) (ec99905_8209_1_1191 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1468 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1195 e ec99905_8209_1_359 ec99905_8209_1_758 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1194 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8209_1_678 e) (nat_lit 0) ec99905_8209_1_328 (ec99905_8209_1_1198 e) (ec99905_8209_1_1192 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)) (ec99905_8209_1_681 e)) (ec99905_8209_1_1195 e ec99905_8209_1_336 ec99905_8209_1_656 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_1194 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (nat_lit 0) ec99905_8209_1_287 (ec99905_8209_1_1198 e) (ec99905_8209_1_1192 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (ec99905_8209_1_108 ec99905_8209_1_662 (Nat.add ec99905_8209_1_300 ec99905_8209_1_413) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_411 (nat_lit 0) ec99905_8209_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_8209_1_707) (ec99905_8209_1_710 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_8209_1_707 ec99905_8209_1_300 ec99905_8209_1_413 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_8209_1_707 ec99905_8209_1_190 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_8209_1_707 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_8209_1_707) (ec99905_8209_1_708 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec99905_8209_1_1129) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec99905_8209_1_707 ec99905_8209_1_163 ec99905_8209_1_411 ec99905_8209_1_202 ec99905_8209_1_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_8209_1_707 ec99905_8209_1_86 ec99905_8209_1_129 (nat_lit 2) (ec99905_8209_1_710 (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec99905_8209_1_1129)) (ec99905_8209_1_708 ec99905_8209_1_22 ec99905_8209_1_411 ec99905_8209_1_288 ec99905_8209_1_705) ec99905_8209_1_625))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8209_1_1194 e) (ec99905_8209_1_850 e) (ec99905_8209_1_885 e) ec99905_8209_1_536 ec99905_8209_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_8209_1_1194 e) (ec99905_8209_1_678 e) ec99905_8209_1_411 ec99905_8209_1_340 ec99905_8209_1_252 (ec99905_8209_1_1191 e ec99905_8209_1_56 (ec99905_8209_1_678 e) (ec99905_8209_1_1038 e) (ec99905_8209_1_1186 e)) (ec99905_8209_1_1191 e ec99905_8209_1_22 ec99905_8209_1_411 (ec99905_8209_1_921 e) (ec99905_8209_1_1433 e))) (ec99905_8209_1_1192 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_8209_1_1468 e)) (ec99905_8209_1_851 e))))

private theorem ec99905_8209_1_1605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_714 (ec99905_8209_1_1518 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_714 (ec99905_8209_1_1033 e) (ec99905_8209_1_1518 e) (ec99905_8209_1_1601 e)

private theorem ec99905_8209_1_1607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_169 (ec99905_8209_1_673 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 96469004) ec99905_8209_1_142 (ec99905_8209_1_980 e) (Nat.add ec99905_8209_1_596 ec99905_8209_1_590) ec99905_8209_1_169 (ec99905_8209_1_673 e) (Nat.mul (nat_lit 24117248) ec99905_8209_1_228) (ec99905_8209_1_159 ec99905_8209_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_1027 e) ec99905_8209_1_86 ec99905_8209_1_228 (nat_lit 24117248) (ec99905_8209_1_1029 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96469004)) (ec99905_8209_1_1413 e))) (ec99905_8209_1_1028 e ec99905_8209_1_12 (ec99905_8209_1_673 e) ec99905_8209_1_244 (ec99905_8209_1_1362 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1027 e) ec99905_8209_1_596 ec99905_8209_1_590 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1027 e) ec99905_8209_1_550 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_1027 e) ec99905_8209_1_177 (ec99905_8209_1_495 e) ec99905_8209_1_270 ec99905_8209_1_338 (ec99905_8209_1_1039 e ec99905_8209_1_86 ec99905_8209_1_197 (nat_lit 12058624) (ec99905_8209_1_1028 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 96469004)) (ec99905_8209_1_1413 e))) (ec99905_8209_1_1029 e ec99905_8209_1_84 (ec99905_8209_1_495 e) (ec99905_8209_1_811 e) (ec99905_8209_1_1031 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 52690948) ec99905_8209_1_135 (ec99905_8209_1_923 e) (Nat.add ec99905_8209_1_574 ec99905_8209_1_679) ec99905_8209_1_177 (ec99905_8209_1_495 e) (Nat.mul (nat_lit 12058624) ec99905_8209_1_213) (ec99905_8209_1_167 ec99905_8209_1_83) (ec99905_8209_1_1044 e (nat_lit 12058624) (ec99905_8209_1_1435 e)) (ec99905_8209_1_960 e ec99905_8209_1_83 (ec99905_8209_1_495 e) (ec99905_8209_1_697 e) (ec99905_8209_1_961 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_962 e) ec99905_8209_1_574 ec99905_8209_1_679 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_962 e) ec99905_8209_1_479 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_962 e) ec99905_8209_1_175 (ec99905_8209_1_563 e) ec99905_8209_1_261 ec99905_8209_1_249 (ec99905_8209_1_966 e ec99905_8209_1_86 ec99905_8209_1_192 (nat_lit 200) (ec99905_8209_1_960 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52690948)) (ec99905_8209_1_1399 e))) (ec99905_8209_1_963 e ec99905_8209_1_5 (ec99905_8209_1_563 e) ec99905_8209_1_254 (ec99905_8209_1_1339 e)) (ec99905_8209_1_1588 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8209_1_962 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8209_1_563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_495 e) ec99905_8209_1_160) ec99905_8209_1_326 ec99905_8209_1_541 (ec99905_8209_1_966 e (ec99905_8209_1_563 e) ec99905_8209_1_260 (nat_lit 65536) (ec99905_8209_1_960 e ec99905_8209_1_5 (ec99905_8209_1_563 e) ec99905_8209_1_254 (ec99905_8209_1_1339 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8209_1_962 e) (ec99905_8209_1_495 e) ec99905_8209_1_160 ec99905_8209_1_330 ec99905_8209_1_264 (ec99905_8209_1_963 e ec99905_8209_1_83 (ec99905_8209_1_495 e) (ec99905_8209_1_697 e) (ec99905_8209_1_961 e)) (ec99905_8209_1_1044 e (nat_lit 1048576) (ec99905_8209_1_1435 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_8209_1_495 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_8209_1_98 e) ec99905_8209_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 1))).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8209_1_1027 e) (ec99905_8209_1_566 e) (ec99905_8209_1_673 e) ec99905_8209_1_351 ec99905_8209_1_297 (ec99905_8209_1_1039 e (ec99905_8209_1_495 e) ec99905_8209_1_335 (nat_lit 2) (ec99905_8209_1_1028 e ec99905_8209_1_84 (ec99905_8209_1_495 e) (ec99905_8209_1_811 e) (ec99905_8209_1_1031 e))) (ec99905_8209_1_1029 e ec99905_8209_1_12 (ec99905_8209_1_673 e) ec99905_8209_1_244 (ec99905_8209_1_1362 e)) (ec99905_8209_1_1076 e)))

private theorem ec99905_8209_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_8209_1_673 e) (ec99905_8209_1_694 e) → @LT.lt Real Real.instLT ec99905_8209_1_169 (ec99905_8209_1_694 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec99905_8209_1_169 (ec99905_8209_1_673 e) (ec99905_8209_1_694 e) (ec99905_8209_1_1607 e ec_h0)

private theorem ec99905_8209_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_169 (ec99905_8209_1_694 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1609 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_8209_1_694 e) (ec99905_8209_1_673 e) (ec99905_8209_1_682 e))

private theorem ec99905_8209_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_640 (ec99905_8209_1_546 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 14640) ec99905_8209_1_195 (ec99905_8209_1_993 e) (Nat.add ec99905_8209_1_807 ec99905_8209_1_785) ec99905_8209_1_640 (ec99905_8209_1_546 e) (Nat.add ec99905_8209_1_334 ec99905_8209_1_386) (ec99905_8209_1_236 ec99905_8209_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8209_1_1046 e) ec99905_8209_1_151 ec99905_8209_1_505 ec99905_8209_1_334 ec99905_8209_1_386 (ec99905_8209_1_1047 e ec99905_8209_1_17 ec99905_8209_1_151 ec99905_8209_1_282 (ec99905_8209_1_1428 e)) (ec99905_8209_1_1061 e ec99905_8209_1_446 ec99905_8209_1_368 (nat_lit 64) (ec99905_8209_1_1047 e ec99905_8209_1_62 ec99905_8209_1_446 ec99905_8209_1_529 (ec99905_8209_1_1381 e)))) (ec99905_8209_1_1055 e ec99905_8209_1_118 (ec99905_8209_1_546 e) ec99905_8209_1_801 (ec99905_8209_1_1057 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_8209_1_1066 e ec99905_8209_1_807 ec99905_8209_1_785 Bool.true Bool.true (ec99905_8209_1_1066 e ec99905_8209_1_404 ec99905_8209_1_648 Bool.false Bool.true (ec99905_8209_1_1068 e ec99905_8209_1_353 Bool.false (nat_lit 9) (ec99905_8209_1_1069 e ec99905_8209_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_319 (nat_lit 0) (ec99905_8209_1_1055 e ec99905_8209_1_17 ec99905_8209_1_151 ec99905_8209_1_282 (ec99905_8209_1_1428 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8209_1_1046 e)) ec99905_8209_1_304)) (ec99905_8209_1_1068 e ec99905_8209_1_633 Bool.true (nat_lit 63) (ec99905_8209_1_1062 e ec99905_8209_1_515 ec99905_8209_1_174 ec99905_8209_1_396 ec99905_8209_1_324 (ec99905_8209_1_1067 e ec99905_8209_1_446 ec99905_8209_1_345 (nat_lit 10) (ec99905_8209_1_1055 e ec99905_8209_1_62 ec99905_8209_1_446 ec99905_8209_1_529 (ec99905_8209_1_1381 e))) (ec99905_8209_1_1061 e ec99905_8209_1_86 ec99905_8209_1_278 (nat_lit 7) (ec99905_8209_1_1464 e)) ec99905_8209_1_1494))) (ec99905_8209_1_1066 e ec99905_8209_1_649 ec99905_8209_1_370 Bool.false Bool.true (ec99905_8209_1_1068 e ec99905_8209_1_636 Bool.false (nat_lit 9) (ec99905_8209_1_1069 e ec99905_8209_1_161 (ec99905_8209_1_546 e) ec99905_8209_1_311 ec99905_8209_1_382 (ec99905_8209_1_1067 e ec99905_8209_1_86 ec99905_8209_1_291 (nat_lit 300) (ec99905_8209_1_1055 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_8209_1_1452 e))) (ec99905_8209_1_1047 e ec99905_8209_1_118 (ec99905_8209_1_546 e) ec99905_8209_1_801 (ec99905_8209_1_1057 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 1216) ec99905_8209_1_106 (ec99905_8209_1_828 e) (Nat.add ec99905_8209_1_576 ec99905_8209_1_593) ec99905_8209_1_161 (ec99905_8209_1_546 e) (Nat.mul (nat_lit 300) ec99905_8209_1_193) (ec99905_8209_1_179 ec99905_8209_1_76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_883 e) ec99905_8209_1_86 ec99905_8209_1_193 (nat_lit 300) (ec99905_8209_1_879 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_8209_1_1377 e))) (ec99905_8209_1_881 e ec99905_8209_1_76 (ec99905_8209_1_546 e) (ec99905_8209_1_527 e) (ec99905_8209_1_877 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_883 e) ec99905_8209_1_576 ec99905_8209_1_593 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_883 e) ec99905_8209_1_494 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_883 e) ec99905_8209_1_162 (ec99905_8209_1_152 e) ec99905_8209_1_274 ec99905_8209_1_265 (ec99905_8209_1_893 e ec99905_8209_1_86 ec99905_8209_1_221 (nat_lit 100) (ec99905_8209_1_881 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_8209_1_1377 e))) (ec99905_8209_1_879 e ec99905_8209_1_40 (ec99905_8209_1_152 e) ec99905_8209_1_251 (ec99905_8209_1_1256 e)) (ec99905_8209_1_1361 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8209_1_883 e) (ec99905_8209_1_241 e) (ec99905_8209_1_546 e) ec99905_8209_1_323 ec99905_8209_1_309 (ec99905_8209_1_893 e (ec99905_8209_1_152 e) ec99905_8209_1_243 (nat_lit 3) (ec99905_8209_1_881 e ec99905_8209_1_40 (ec99905_8209_1_152 e) ec99905_8209_1_251 (ec99905_8209_1_1256 e))) (ec99905_8209_1_879 e ec99905_8209_1_76 (ec99905_8209_1_546 e) (ec99905_8209_1_527 e) (ec99905_8209_1_877 e)) (ec99905_8209_1_401 e)))))) (ec99905_8209_1_1068 e ec99905_8209_1_325 Bool.true (nat_lit 2551) (ec99905_8209_1_1062 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_278 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8209_1_1046 e)) (ec99905_8209_1_1464 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_8209_1_1623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_480 e) ec99905_8209_1_154 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8209_1_480 e) ec99905_8209_1_154) (ec99905_8209_1_546 e) ec99905_8209_1_640 (ec99905_8209_1_87 (ec99905_8209_1_480 e) ec99905_8209_1_86 ((ec99905_8209_1_377 e).1 (ec99905_8209_1_796 e ec_h0))) (ec99905_8209_1_1619 e ec_h0)

private theorem ec99905_8209_1_1625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_480 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_8209_1_480 e) ec99905_8209_1_154 (ec99905_8209_1_1623 e ec_h0)

private theorem ec99905_8209_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.add ec99905_8209_1_275 ec99905_8209_1_318) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1121 e ec99905_8209_1_169 (ec99905_8209_1_694 e) ec99905_8209_1_275 ec99905_8209_1_318 (ec99905_8209_1_1117 e ec99905_8209_1_86 ec99905_8209_1_214 (nat_lit 24117248) (ec99905_8209_1_1114 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322192121860)) (ec99905_8209_1_1445 e))) (ec99905_8209_1_1115 e ec99905_8209_1_52 (ec99905_8209_1_694 e) (ec99905_8209_1_822 e) (ec99905_8209_1_1112 e)) (ec99905_8209_1_1615 e ec_h0)

private theorem ec99905_8209_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_8209_1_553) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1116 e) ec99905_8209_1_553 Bool.true (nat_lit 65535) (ec99905_8209_1_1631 e ec_h0)

private theorem ec99905_8209_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) ec99905_8209_1_676 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.add ec99905_8209_1_597 ec99905_8209_1_676) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1116 e) ec99905_8209_1_597 ec99905_8209_1_676 Bool.true Bool.true (ec99905_8209_1_1632 e ec_h0)

private theorem ec99905_8209_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_480 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_692) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_692 (ec99905_8209_1_480 e) (ec99905_8209_1_1515 e) (ec99905_8209_1_1605 e)

private theorem ec99905_8209_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_692 (ec99905_8209_1_1515 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_692 (ec99905_8209_1_480 e) (ec99905_8209_1_1515 e) (ec99905_8209_1_1605 e)

private theorem ec99905_8209_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1116 e) (Nat.add ec99905_8209_1_597 ec99905_8209_1_676) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1635 e ec_h0 (ec99905_8209_1_1121 e (ec99905_8209_1_715 e) (ec99905_8209_1_756 e) ec99905_8209_1_356 ec99905_8209_1_517 (ec99905_8209_1_1117 e (ec99905_8209_1_694 e) ec99905_8209_1_321 (nat_lit 65536) (ec99905_8209_1_1114 e ec99905_8209_1_52 (ec99905_8209_1_694 e) (ec99905_8209_1_822 e) (ec99905_8209_1_1112 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8209_1_1116 e) (ec99905_8209_1_678 e) ec99905_8209_1_160 ec99905_8209_1_294 ec99905_8209_1_271 (ec99905_8209_1_1115 e ec99905_8209_1_6 (ec99905_8209_1_678 e) ec99905_8209_1_295 (ec99905_8209_1_1395 e)) (ec99905_8209_1_1148 e (nat_lit 1048576) (ec99905_8209_1_1463 e))) (ec99905_8209_1_1137 e))

private theorem ec99905_8209_1_1660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_677 (ec99905_8209_1_1510 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_677 (ec99905_8209_1_762 e) (ec99905_8209_1_1510 e) (ec99905_8209_1_1639 e)

private theorem ec99905_8209_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8209_1_158 (ec99905_8209_1_678 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 6322192121860) ec99905_8209_1_125 (ec99905_8209_1_1083 e) (Nat.add ec99905_8209_1_597 ec99905_8209_1_676) ec99905_8209_1_158 (ec99905_8209_1_678 e) (Nat.mul (nat_lit 1580546916352) ec99905_8209_1_222) (ec99905_8209_1_173 ec99905_8209_1_6) (ec99905_8209_1_1148 e (nat_lit 1580546916352) (ec99905_8209_1_1463 e)) (ec99905_8209_1_1114 e ec99905_8209_1_6 (ec99905_8209_1_678 e) ec99905_8209_1_295 (ec99905_8209_1_1395 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_8209_1_1648 e ec_h0)

private theorem ec99905_8209_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add ec99905_8209_1_293 ec99905_8209_1_312) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1023 e ec99905_8209_1_158 (ec99905_8209_1_678 e) ec99905_8209_1_293 ec99905_8209_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1013 e) ec99905_8209_1_86 ec99905_8209_1_205 (nat_lit 1580546916352) (ec99905_8209_1_1014 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6322187665416)) (ec99905_8209_1_1407 e))) (ec99905_8209_1_1015 e ec99905_8209_1_79 (ec99905_8209_1_678 e) ec99905_8209_1_653 (ec99905_8209_1_1012 e)) (ec99905_8209_1_1664 e ec_h0)

private theorem ec99905_8209_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) ec99905_8209_1_344 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add ec99905_8209_1_558 ec99905_8209_1_344) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1018 e ec99905_8209_1_558 ec99905_8209_1_344 Bool.true Bool.true (ec99905_8209_1_1667 e ec_h0)

private theorem ec99905_8209_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add ec99905_8209_1_558 ec99905_8209_1_344) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1669 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8209_1_1013 e) ec99905_8209_1_255 Bool.true (nat_lit 1580546916349) (ec99905_8209_1_1023 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8209_1_86 (nat_lit 0) ec99905_8209_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8209_1_1013 e)) (ec99905_8209_1_1442 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec99905_8209_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_665 (ec99905_8209_1_1507 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_665 (ec99905_8209_1_604 e) (ec99905_8209_1_1507 e) (ec99905_8209_1_1660 e)

private theorem ec99905_8209_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1013 e) (Nat.add ec99905_8209_1_504 ec99905_8209_1_684) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1018 e ec99905_8209_1_504 ec99905_8209_1_684 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_1013 e) ec99905_8209_1_411 ec99905_8209_1_163 ec99905_8209_1_273 ec99905_8209_1_298 (ec99905_8209_1_1014 e ec99905_8209_1_36 ec99905_8209_1_411 ec99905_8209_1_280 (ec99905_8209_1_1360 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8209_1_1013 e) ec99905_8209_1_86 ec99905_8209_1_194 (nat_lit 2) (ec99905_8209_1_1442 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_8209_1_411 ec99905_8209_1_163 ec99905_8209_1_625)) (ec99905_8209_1_1671 e ec_h0)

private theorem ec99905_8209_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_8209_1_411 (ec99905_8209_1_678 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 6322187665416) ec99905_8209_1_143 (ec99905_8209_1_965 e) (Nat.add ec99905_8209_1_504 ec99905_8209_1_684) ec99905_8209_1_411 (ec99905_8209_1_678 e) (ec99905_8209_1_157 ec99905_8209_1_36) (ec99905_8209_1_147 ec99905_8209_1_79) (ec99905_8209_1_1015 e ec99905_8209_1_36 ec99905_8209_1_411 ec99905_8209_1_280 (ec99905_8209_1_1360 e)) (ec99905_8209_1_1014 e ec99905_8209_1_79 (ec99905_8209_1_678 e) ec99905_8209_1_653 (ec99905_8209_1_1012 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_8209_1_1679 e ec_h0)

private theorem ec99905_8209_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1185 e) (Nat.add ec99905_8209_1_246 ec99905_8209_1_331) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8209_1_1185 e) ec99905_8209_1_411 (ec99905_8209_1_678 e) ec99905_8209_1_246 ec99905_8209_1_331 (ec99905_8209_1_1189 e ec99905_8209_1_31 ec99905_8209_1_411 (ec99905_8209_1_918 e) (ec99905_8209_1_1434 e)) (ec99905_8209_1_1432 e) (ec99905_8209_1_1681 e ec_h0)

private theorem ec99905_8209_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_654 (ec99905_8209_1_1498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_654 (ec99905_8209_1_1157 e) (ec99905_8209_1_1498 e) (ec99905_8209_1_1675 e)

private theorem ec99905_8209_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1185 e) (Nat.add ec99905_8209_1_655 ec99905_8209_1_555) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8209_1_1185 e) ec99905_8209_1_655 ec99905_8209_1_555 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_8209_1_1185 e) (ec99905_8209_1_885 e) (ec99905_8209_1_850 e) ec99905_8209_1_181 ec99905_8209_1_561 (ec99905_8209_1_1189 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_8209_1_1469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8209_1_1185 e) (ec99905_8209_1_678 e) ec99905_8209_1_411 ec99905_8209_1_331 ec99905_8209_1_272 (ec99905_8209_1_1432 e) (ec99905_8209_1_1187 e ec99905_8209_1_31 ec99905_8209_1_411 (ec99905_8209_1_918 e) (ec99905_8209_1_1434 e))) (ec99905_8209_1_851 e)) (ec99905_8209_1_1685 e ec_h0)

private theorem ec99905_8209_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_643 (ec99905_8209_1_1493 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_643 (ec99905_8209_1_683 e) (ec99905_8209_1_1493 e) (ec99905_8209_1_1693 e)

private theorem ec99905_8209_1_1711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_8209_1_885 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec99905_8209_1_104 (ec99905_8209_1_1170 e) (Nat.add ec99905_8209_1_655 ec99905_8209_1_555) (ec99905_8209_1_885 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8209_1_678 e)) (ec99905_8209_1_172 (nat_lit 1)) (Nat.mul (nat_lit 2) ec99905_8209_1_327) (ec99905_8209_1_1187 e (nat_lit 1) (ec99905_8209_1_885 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_8209_1_1469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8209_1_1185 e) (ec99905_8209_1_678 e) ec99905_8209_1_327 (nat_lit 2) (ec99905_8209_1_1189 e ec99905_8209_1_71 (ec99905_8209_1_678 e) (ec99905_8209_1_1036 e) (ec99905_8209_1_1193 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_8209_1_1705 e ec_h0)

private theorem ec99905_8209_1_1719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_634 (ec99905_8209_1_1490 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_634 (ec99905_8209_1_803 e) (ec99905_8209_1_1490 e) (ec99905_8209_1_1708 e)

private theorem ec99905_8209_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_606 (ec99905_8209_1_1476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_606 (ec99905_8209_1_1229 e) (ec99905_8209_1_1476 e) (ec99905_8209_1_1719 e)

private theorem ec99905_8209_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_577 (ec99905_8209_1_1474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_577 (ec99905_8209_1_495 e) (ec99905_8209_1_1474 e) (ec99905_8209_1_1733 e)

private theorem ec99905_8209_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_8209_1_885 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_8209_1_678 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_85 (nat_lit 1) (ec99905_8209_1_885 e) (ec99905_8209_1_678 e) (ec99905_8209_1_1604 e) (ec99905_8209_1_1711 e ec_h0)

private theorem ec99905_8209_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_562 (ec99905_8209_1_1448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_562 (ec99905_8209_1_1333 e) (ec99905_8209_1_1448 e) (ec99905_8209_1_1742 e)

private theorem ec99905_8209_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_511 (ec99905_8209_1_1430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_511 (ec99905_8209_1_673 e) (ec99905_8209_1_1430 e) (ec99905_8209_1_1754 e)

private theorem ec99905_8209_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_472 (ec99905_8209_1_1405 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_472 (ec99905_8209_1_694 e) (ec99905_8209_1_1405 e) (ec99905_8209_1_1761 e)

private theorem ec99905_8209_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (ec99905_8209_1_694 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_472) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_472 (ec99905_8209_1_694 e) (ec99905_8209_1_1405 e) (ec99905_8209_1_1761 e)

private theorem ec99905_8209_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) ec99905_8209_1_506 ec99905_8209_1_837 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) (Nat.add ec99905_8209_1_912 ec99905_8209_1_837) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1543 e (ec99905_8209_1_694 e) ec99905_8209_1_506 ec99905_8209_1_912 ec99905_8209_1_837 (ec99905_8209_1_1773 e)

private theorem ec99905_8209_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_437 (ec99905_8209_1_1398 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_437 ec99905_8209_1_50 (ec99905_8209_1_1398 e) (ec99905_8209_1_1772 e)

private theorem ec99905_8209_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_399 (ec99905_8209_1_1382 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_399 (ec99905_8209_1_716 e) (ec99905_8209_1_1382 e) (ec99905_8209_1_1781 e)

private theorem ec99905_8209_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_355 (ec99905_8209_1_1330 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_355 (ec99905_8209_1_737 e) (ec99905_8209_1_1330 e) (ec99905_8209_1_1792 e)

private theorem ec99905_8209_1_1813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_339 (ec99905_8209_1_1251 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_339 (ec99905_8209_1_489 e) (ec99905_8209_1_1251 e) (ec99905_8209_1_1804 e)

private theorem ec99905_8209_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_253 (ec99905_8209_1_1228 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_253 ec99905_8209_1_47 (ec99905_8209_1_1228 e) (ec99905_8209_1_1813 e)

private theorem ec99905_8209_1_1826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_229 (ec99905_8209_1_999 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_229 (ec99905_8209_1_903 e) (ec99905_8209_1_999 e) (ec99905_8209_1_1821 e)

private theorem ec99905_8209_1_1827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8209_1_903 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 ec99905_8209_1_229) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e ec99905_8209_1_229 (ec99905_8209_1_903 e) (ec99905_8209_1_999 e) (ec99905_8209_1_1821 e)

private theorem ec99905_8209_1_1839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_121 (ec99905_8209_1_835 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_121 ec99905_8209_1_446 (ec99905_8209_1_835 e) (ec99905_8209_1_1826 e)

private theorem ec99905_8209_1_1840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) ec99905_8209_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8209_1_738 ec99905_8209_1_121) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1534 e ec99905_8209_1_121 ec99905_8209_1_446 (ec99905_8209_1_835 e) (ec99905_8209_1_1826 e)

private theorem ec99905_8209_1_1842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) ec99905_8209_1_1146 → @LE.le Real Real.instLE (ec99905_8209_1_903 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_834 ec99905_8209_1_1146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1541 e (ec99905_8209_1_903 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) ec99905_8209_1_834 ec99905_8209_1_1146 (ec99905_8209_1_1827 e)

private theorem ec99905_8209_1_1844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_53 (ec99905_8209_1_702 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_53 ec99905_8209_1_151 (ec99905_8209_1_702 e) (ec99905_8209_1_1839 e)

private theorem ec99905_8209_1_1849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_8209_1_446) (Nat.mul (nat_lit 1) ec99905_8209_1_820) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1550 e (nat_lit 1) (ec99905_8209_1_1840 e)

private theorem ec99905_8209_1_1856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e) ec99905_8209_1_43 ec99905_8209_1_296 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1531 e ec99905_8209_1_43 (ec99905_8209_1_575 e) ec99905_8209_1_296 (ec99905_8209_1_1844 e)

private theorem ec99905_8209_1_1866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23611832414348226074400) ec99905_8209_1_738 (ec99905_8209_1_1529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8209_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8209_1_738 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1533 e (nat_lit 1) ec99905_8209_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23611832414348226074400)) (ec99905_8209_1_1856 e)

private theorem ec99905_8209_1_1873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8209_1_86)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8209_1_759) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1537 e ec99905_8209_1_86 ec99905_8209_1_759 (nat_lit 18446744073709551616) (ec99905_8209_1_1866 e)

private theorem ec99905_8209_1_1883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (ec99905_8209_1_480 e) ec99905_8209_1_1008 → @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_480 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_790 ec99905_8209_1_1008) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1536 e ec99905_8209_1_154 (ec99905_8209_1_480 e) ec99905_8209_1_790 ec99905_8209_1_1008 (ec99905_8209_1_1873 e)

private theorem ec99905_8209_1_1924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8209_1_154 (ec99905_8209_1_480 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_790 ec99905_8209_1_1008) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1883 e (ec99905_8209_1_1638 e)

private theorem ec99905_8209_1_1965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_790 ec99905_8209_1_1008) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1924 e (ec99905_8209_1_1625 e ec_h0)

private theorem ec99905_8209_1_1975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 319)) ec99905_8209_1_1171) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1171 Bool.true (nat_lit 319) (ec99905_8209_1_1965 e ec_h0)

private theorem ec99905_8209_1_1984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) ec99905_8209_1_1262 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1175 ec99905_8209_1_1262) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1540 e ec99905_8209_1_1175 ec99905_8209_1_1262 Bool.true Bool.false (ec99905_8209_1_1975 e ec_h0)

private theorem ec99905_8209_1_1999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8209_1_1532 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) (Nat.add ec99905_8209_1_912 ec99905_8209_1_837) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1779 e (ec99905_8209_1_1849 e)

private theorem ec99905_8209_1_2071 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8209_1_903 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8209_1_694 e) ec99905_8209_1_506) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_834 ec99905_8209_1_1146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8209_1_1842 e (ec99905_8209_1_1999 e)

private theorem ec99905_8209_1_2093 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_834 ec99905_8209_1_1146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_2071 e (ec99905_8209_1_1744 e ec_h0)

private theorem ec99905_8209_1_2095 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.mul (Nat.succ (nat_lit 39)) ec99905_8209_1_1258) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1539 e ec99905_8209_1_1258 Bool.false (nat_lit 39) (ec99905_8209_1_2093 e ec_h0)

private theorem ec99905_8209_1_2113_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8209_1_1532 e) (Nat.add ec99905_8209_1_1175 ec99905_8209_1_1262) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8209_1_1984 e ec_h0 (ec99905_8209_1_2095 e ec_h0)

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8209_1_2113_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8209_1_2113_s841_oai
