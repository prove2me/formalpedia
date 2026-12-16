-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_bound_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:03:00.814208+00:00
-- url     : https://prove2.me/submissions/ee382b15-4abf-4f87-b959-28bba8d8478c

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
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_3a.hex_57.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_Small_opBound_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841
import Theorems.hex_4f.hex_ff.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_toll_to_quota_s841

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
local infix:70 " ⋆ₗ " => RealTerm.scale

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

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kproduct (b : Bool) (n k u v : Nat) (e : n.beq (u ^ k * v) = true)
    (p : ((1 : Nat).ble u && (1 : Nat).ble v) = true) :
    K b n 1 = (k ⋆ₗ K b u 1) +ₗ K b v 1 := by
  have hu : 0 < ((u ^ k : Nat):ℝ) := by rw [Nat.cast_pow]; exact pow_pos (pos p).1 _
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Nat.cast_mul, L_mul hu.ne' (pos p).2.ne', Kpow]
  simp [K, RealTerm.add]

theorem enclose (b : Bool) (n d l u : Nat) (p : (1 : Nat).ble n = true)
    (h : (((1 : ℕ) <<< l).ble (n ^ d) && (n ^ d).ble (1 <<< u)) = true) :
    l ⋆ₗ L b 2 ≤ d ⋆ₗ K b n 1 ∧
    d ⋆ₗ K b n 1 ≤ u ⋆ₗ L b 2 := by
  rw [← K2, ← Kpow, ← Kpow, ← Kpow]
  simp only [Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hn : 0 < n := Nat.le_of_ble_eq_true p
  exact ⟨L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hl)),
    L_le (by positivity) (Nat.cast_le.mpr (Nat.le_of_ble_eq_true hu))⟩

end Scale

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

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
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

-- `MvPolynomial.coeff` (exponent before the polynomial) is now in Mathlib.

theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m

theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

end MvPolynomial
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace VecSmall

variable {K : Type} [NormedField K] {x y : B → K}

lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le

end VecSmall

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩

end

variable {K : Type} [NormedField K]

lemma mul {g h : GL B K} (hg : GLBound r g) (hh : GLBound s h) :
    GLBound (r + s + log (Fintype.card B)) (g * h) := by
  refine ⟨hg.mat.mul hh.mat, ?_⟩
  rw [_root_.mul_inv_rev, add_comm r]
  exact hh.inv.mat.mul hg.inv.mat

end GLBound

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

variable {R S : Type*}

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

variable [Finite σ]

lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le

@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

variable {out inp f}

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

end subMat

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]

end Weighted

end MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl

@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]

@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a

@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

end Graded

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n

lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)

open scoped NNReal

lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl

lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

end Seminorm

section Norm

variable [SeminormedCommRing R]

lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]

lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp

lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]

lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]

lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m

lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m

lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

variable [DecidableEq S]

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

end Blocks

/-! ## Size -/

lemma fee_one : Fee K 1 := .inl rfl

lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num

lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]

lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge

lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j

lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)

lemma small_register (ha : 0 ≤ a) {M : Matrix e.B e.B K} (hM : MatSmall a M) :
    MatSmall (e.toll a 1) (registerMat e M) :=
  small_aff_plain ha (small_blocks hM .zero .zero (MatSmall.one.mono ha)) VecSmall.zero

lemma Control.Small.mono {ctl : e.Control K} (h : ctl.Small a) (ha : a ≤ b) :
    ctl.Small b :=
  ⟨fun _ _ => (h.speed _ _).mono ha, h.pen.mono ha⟩

/-! ## Perturbations -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

variable {e : Layout}

namespace Paths
variable {w : e.WorldData} (f : Paths w)

variable (M : Matrix e.B e.B ℂ)

lemma bound_speed {r} (hr : 0 ≤ r) (hm : MatSmall r M) (b a) :
    VecSmall (r + 2 * e.s) ((f.dial M).speed b a) := by
  have hmem : MatSmall r (memoryGain M b) := by
    cases b
    · rintro (i | i)
      · exact hm i
      · exact (MatSmall.one.neg.mono hr) i
    · rintro (i | i)
      · exact hm.neg i
      · exact MatSmall.zero i
  have hp : MatSmall (r + 2 * e.s) (memoryGain M b * f.L) :=
    (hmem.mul f.bound_L).mono (by linarith [e.log_cardB])
  intro i
  rw [dial, norm_div, Complex.norm_natCast]
  exact le_trans (div_le_self (norm_nonneg _) (by exact_mod_cast NeZero.one_le ..)) (hp i a)

end Paths

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

variable [CharZero K]

/-! ## Whole gate operations -/

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

lemma Paths.dial_small (f : Paths w) {M} (hm : MatSmall a M) (ha : 0 ≤ a) :
    (f.dial M).Small (a + 2*e.s) :=
  ⟨f.bound_speed M ha hm, (f.valid.P_bound false).mat.mono (by linarith [e.one_le_s])⟩

lemma small_ideal (hw : w.Valid) {T : GL e.B ℤ} (hT : GLBound e.s T) (v perm) :
    MatSmall (e.toll (5*e.s) 1) (w.ideal v T perm) := by
  have h := ((hw.P_bound (!v)).mul hT.complex).mul (hw.P_bound v).inv
  have h' : GLBound (5*e.s) (w.action v T) := h.mono (by linarith [e.log_cardB])
  exact small_routed perm (fun _ => small_register (by positivity) h'.mat)

lemma Paths.move_small (f : Paths w) (v i) :
    MatSmall (e.toll (5*e.s) 1) (f.move v i) := by
  cases v
  · exact small_ideal f.valid (f.bound_T _) _ _
  · exact small_ideal f.valid (f.bound_T _).inv _ _

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_pos : 0 < e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (@And.right (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@And.right (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) h)))) ((by decide +kernel))))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9642_1_3 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec99905_9642_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_3 e ec_h0).2

private theorem ec99905_9642_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_6 e ec_h0).1

private theorem ec99905_9642_1_24 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_12 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_9642_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_12 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_12 e) → @LE.le Real Real.instLE (ec99905_9642_1_12 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9642_1_12 e) ec99905_9642_1_10) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9642_1_12 e) ec99905_9642_1_10 ((by decide +kernel))).2

private theorem ec99905_9642_1_29 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9642_1_26)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9642_1_26)) ec99905_9642_1_26) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_9642_1_26

private theorem ec99905_9642_1_35 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9642_1_32 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9642_1_32 e))) (ec99905_9642_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_9642_1_32 e)

private theorem ec99905_9642_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9642_1_32 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9642_1_35 e).1

private theorem ec99905_9642_1_47 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LT.lt Real Real.instLT (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_33 e) → @LE.le Real Real.instLE (ec99905_9642_1_33 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9642_1_5 e) → @LE.le Real Real.instLE (ec99905_9642_1_5 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_33 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_5 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_33 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9642_1_5 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)

private theorem ec99905_9642_1_100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9642_1_33 e) (ec99905_9642_1_5 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9642_1_47 e).1 ((ec99905_9642_1_24 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9642_1_38 e) (ec99905_9642_1_12 e) (ec99905_9642_1_39 e) (ec99905_9642_1_7 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9642_1_13 (ec99905_9642_1_5 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_9642_1_6 e ec_h0).2)

private theorem ec99905_9642_1_114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_34 (ec99905_9642_1_112 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9642_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81003282480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81003282480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81003282480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9642_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)

private theorem ec99905_9642_1_119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_9642_1_116 e)

private theorem ec99905_9642_1_126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_30 (ec99905_9642_1_110 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e)

private theorem ec99905_9642_1_127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_27 (ec99905_9642_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)

private theorem ec99905_9642_1_128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_25 (ec99905_9642_1_105 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)

private theorem ec99905_9642_1_129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_23 (ec99905_9642_1_104 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)

private theorem ec99905_9642_1_130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_22 (ec99905_9642_1_101 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)

private theorem ec99905_9642_1_131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_20 (ec99905_9642_1_96 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e)

private theorem ec99905_9642_1_132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_19 (ec99905_9642_1_93 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e)

private theorem ec99905_9642_1_133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_15 (ec99905_9642_1_77 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e)

private theorem ec99905_9642_1_134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_9 (ec99905_9642_1_72 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e)

private theorem ec99905_9642_1_135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e)) ec99905_9642_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9642_1_34 ec99905_9642_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_118 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e)

private theorem ec99905_9642_1_136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) ec99905_9642_1_1 (ec99905_9642_1_53 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_114 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e)

private theorem ec99905_9642_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 196607999)) ec99905_9642_1_81) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_81 Bool.false (nat_lit 196607999) (ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9642_1_13) ec99905_9642_1_26 ec99905_9642_1_50 ec99905_9642_1_69 (ec99905_9642_1_122 e ec99905_9642_1_13 ec99905_9642_1_46 (nat_lit 100) (ec99905_9642_1_117 e ec99905_9642_1_1 ec99905_9642_1_13 (ec99905_9642_1_53 e) (ec99905_9642_1_134 e))) (ec99905_9642_1_118 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_9642_1_26 ec99905_9642_1_13 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))))

private theorem ec99905_9642_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_42 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9642_1_17 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_62 ec99905_9642_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9642_1_17 e)) (ec99905_9642_1_42 e) ec99905_9642_1_62 ec99905_9642_1_54 (ec99905_9642_1_122 e (ec99905_9642_1_17 e) ec99905_9642_1_59 (nat_lit 1000) (ec99905_9642_1_117 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e))) (ec99905_9642_1_118 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e))

private theorem ec99905_9642_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_62 ec99905_9642_1_54) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_138 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9642_1_14 e) ec99905_9642_1_11 ((by decide +kernel))).2.2.1

private theorem ec99905_9642_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 196607)) ec99905_9642_1_80) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_80 Bool.false (nat_lit 196607) (ec99905_9642_1_139 e)

private theorem ec99905_9642_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_43 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_9642_1_18 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_67 ec99905_9642_1_40) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_9642_1_18 e)) (ec99905_9642_1_43 e) ec99905_9642_1_67 ec99905_9642_1_40 (ec99905_9642_1_122 e (ec99905_9642_1_18 e) ec99905_9642_1_61 (nat_lit 3) (ec99905_9642_1_117 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e))) (ec99905_9642_1_118 e (nat_lit 1) (ec99905_9642_1_43 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81003282480)) (ec99905_9642_1_136 e))

private theorem ec99905_9642_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_67 ec99905_9642_1_40) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_141 e (ec99905_9642_1_24 e).2.1

private theorem ec99905_9642_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_102 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_82 ec99905_9642_1_102) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_82 ec99905_9642_1_102 Bool.false Bool.false (ec99905_9642_1_140 e)

private theorem ec99905_9642_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_86 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_79 ec99905_9642_1_86) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_79 ec99905_9642_1_86 Bool.false Bool.false (ec99905_9642_1_142 e)

private theorem ec99905_9642_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e))) (Nat.add ec99905_9642_1_41 ec99905_9642_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_9642_1_116 e) (ec99905_9642_1_43 e) (ec99905_9642_1_8 e) ec99905_9642_1_41 ec99905_9642_1_52 (ec99905_9642_1_117 e (nat_lit 1) (ec99905_9642_1_43 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81003282480)) (ec99905_9642_1_136 e)) (ec99905_9642_1_117 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e))

private theorem ec99905_9642_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9642_1_116 e) (ec99905_9642_1_63 e) ec99905_9642_1_75 → @Eq Real (ec99905_9642_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_121 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) (ec99905_9642_1_63 e) ec99905_9642_1_78 ec99905_9642_1_75 (ec99905_9642_1_145 e)

private theorem ec99905_9642_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9642_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_43 e) (ec99905_9642_1_8 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_146 e (ec99905_9642_1_118 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e))

private theorem ec99905_9642_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_78 ec99905_9642_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_147 e ((ec99905_9642_1_47 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_9642_1_100 e ec_h0))

private theorem ec99905_9642_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9642_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_32 e) ec99905_9642_1_16) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_58 ec99905_9642_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_120 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9642_1_42 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9642_1_32 e) ec99905_9642_1_16) ec99905_9642_1_58 ec99905_9642_1_85 (ec99905_9642_1_122 e (ec99905_9642_1_42 e) ec99905_9642_1_55 (nat_lit 65536) (ec99905_9642_1_117 e ec99905_9642_1_15 (ec99905_9642_1_42 e) (ec99905_9642_1_77 e) (ec99905_9642_1_132 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_9642_1_116 e) (ec99905_9642_1_32 e) ec99905_9642_1_16 ec99905_9642_1_74 ec99905_9642_1_48 (ec99905_9642_1_118 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_9642_1_116 e) ec99905_9642_1_13 ec99905_9642_1_45 (nat_lit 1048576) (ec99905_9642_1_135 e)))

private theorem ec99905_9642_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_58 ec99905_9642_1_85) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_149 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_9642_1_32 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_9642_1_14 e) ec99905_9642_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec99905_9642_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_9642_1_97) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_124 e ec99905_9642_1_97 Bool.true (nat_lit 2) (ec99905_9642_1_150 e)

private theorem ec99905_9642_1_152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_95 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_99 ec99905_9642_1_95) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_99 ec99905_9642_1_95 Bool.true Bool.false (ec99905_9642_1_151 e)

private theorem ec99905_9642_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_94 ec99905_9642_1_84) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_94 ec99905_9642_1_84 Bool.false Bool.false (ec99905_9642_1_124 e ec99905_9642_1_92 Bool.false (nat_lit 2) (ec99905_9642_1_121 e (ec99905_9642_1_32 e) (ec99905_9642_1_44 e) ec99905_9642_1_73 ec99905_9642_1_70 (ec99905_9642_1_117 e ec99905_9642_1_27 (ec99905_9642_1_32 e) (ec99905_9642_1_109 e) (ec99905_9642_1_126 e)) (ec99905_9642_1_118 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)) (ec99905_9642_1_35 e).2)) (ec99905_9642_1_137 e)

private theorem ec99905_9642_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_79 ec99905_9642_1_86) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_144 e (ec99905_9642_1_124 e ec99905_9642_1_83 Bool.false (nat_lit 196607999) (ec99905_9642_1_119 e ec99905_9642_1_31 (ec99905_9642_1_17 e) ec99905_9642_1_66 ec99905_9642_1_57 (ec99905_9642_1_117 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)) (ec99905_9642_1_118 e ec99905_9642_1_19 (ec99905_9642_1_17 e) (ec99905_9642_1_93 e) (ec99905_9642_1_131 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_9642_1_28 (ec99905_9642_1_14 e) (ec99905_9642_1_3 e ec_h0).1 ec99905_9642_1_29.1)))

private theorem ec99905_9642_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_90 ec99905_9642_1_103) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9642_1_123 e ec99905_9642_1_90 ec99905_9642_1_103 Bool.false Bool.false (ec99905_9642_1_124 e ec99905_9642_1_88 Bool.false (nat_lit 196607999) (ec99905_9642_1_121 e ec99905_9642_1_26 ec99905_9642_1_31 ec99905_9642_1_68 ec99905_9642_1_65 (ec99905_9642_1_117 e ec99905_9642_1_23 ec99905_9642_1_26 (ec99905_9642_1_104 e) (ec99905_9642_1_128 e)) (ec99905_9642_1_118 e ec99905_9642_1_22 ec99905_9642_1_31 (ec99905_9642_1_101 e) (ec99905_9642_1_129 e)) ec99905_9642_1_29.2)) (ec99905_9642_1_153 e)

private theorem ec99905_9642_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_99 ec99905_9642_1_95) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_152 e (ec99905_9642_1_148 e ec_h0)

private theorem ec99905_9642_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_82 ec99905_9642_1_102) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_143 e (ec99905_9642_1_154 e ec_h0)

private theorem ec99905_9642_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) ec99905_9642_1_111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_106 ec99905_9642_1_111) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_123 e ec99905_9642_1_106 ec99905_9642_1_111 Bool.false Bool.true (ec99905_9642_1_157 e ec_h0)

private theorem ec99905_9642_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_91 ec99905_9642_1_107) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_123 e ec99905_9642_1_91 ec99905_9642_1_107 Bool.false Bool.true (ec99905_9642_1_124 e ec99905_9642_1_89 Bool.false (nat_lit 2) (ec99905_9642_1_119 e (ec99905_9642_1_44 e) (ec99905_9642_1_18 e) ec99905_9642_1_71 ec99905_9642_1_64 (ec99905_9642_1_117 e ec99905_9642_1_25 (ec99905_9642_1_44 e) (ec99905_9642_1_105 e) (ec99905_9642_1_127 e)) (ec99905_9642_1_118 e ec99905_9642_1_20 (ec99905_9642_1_18 e) (ec99905_9642_1_96 e) (ec99905_9642_1_130 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_9642_1_38 e) (ec99905_9642_1_12 e) (ec99905_9642_1_7 e ec_h0) (ec99905_9642_1_39 e)))) (ec99905_9642_1_156 e ec_h0)

private theorem ec99905_9642_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9642_1_116 e) (Nat.add ec99905_9642_1_106 ec99905_9642_1_111) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9642_1_158 e ec_h0 (ec99905_9642_1_159 e ec_h0)

private theorem ec99905_9642_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 81003282480) ec99905_9642_1_34 (ec99905_9642_1_112 e) (Nat.add ec99905_9642_1_113 ec99905_9642_1_125) (ec99905_9642_1_123 e ec99905_9642_1_113 ec99905_9642_1_125 Bool.true Bool.true (ec99905_9642_1_123 e ec99905_9642_1_98 ec99905_9642_1_108 Bool.true Bool.false (ec99905_9642_1_123 e ec99905_9642_1_87 ec99905_9642_1_56 Bool.true Bool.true (ec99905_9642_1_120 e (ec99905_9642_1_63 e) (ec99905_9642_1_8 e) ec99905_9642_1_76 ec99905_9642_1_49 (ec99905_9642_1_117 e ec99905_9642_1_30 (ec99905_9642_1_63 e) (ec99905_9642_1_110 e) (ec99905_9642_1_115 e)) (ec99905_9642_1_118 e ec99905_9642_1_9 (ec99905_9642_1_8 e) (ec99905_9642_1_72 e) (ec99905_9642_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_9642_1_60 e) (ec99905_9642_1_5 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_9642_1_5 e) (ec99905_9642_1_60 e) h) (ec99905_9642_1_100 e ec_h0))) (ec99905_9642_1_124 e ec99905_9642_1_51 Bool.true (nat_lit 19657654271) (ec99905_9642_1_120 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9642_1_13 (nat_lit 0) ec99905_9642_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_9642_1_116 e)) (ec99905_9642_1_135 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec99905_9642_1_155 e)) (ec99905_9642_1_160 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_le_cap : e.ℓ ≤ e.cap := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9642_1_5 e) (ec99905_9642_1_60 e)) (ec99905_9642_1_161 e ec_h0)))

private theorem ec99905_9724_1_5 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_9724_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9724_1_5 e ec_h0).2

private theorem ec99905_9724_1_11 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_9724_1_8 e ec_h0).1

private theorem ec99905_9724_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_28 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_28 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_9724_1_28 e)

private theorem ec99905_9724_1_34 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_28 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_28 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_9724_1_28 e)

private theorem ec99905_9724_1_39 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_9724_1_28 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_28 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_9724_1_28 e)

private theorem ec99905_9724_1_47 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_24 e) ec99905_9724_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_9724_1_24 e) ec99905_9724_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1

private theorem ec99905_9724_1_50 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_4 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9724_1_20 (ec99905_9724_1_4 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_9724_1_8 e ec_h0).2.1

private theorem ec99905_9724_1_57 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_9724_1_56)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_9724_1_56)) ec99905_9724_1_56) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_9724_1_56

private theorem ec99905_9724_1_62 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_59 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_59 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_9724_1_59 e)

private theorem ec99905_9724_1_64 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_9724_1_63 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_9724_1_63 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_9724_1_63 e)

private theorem ec99905_9724_1_71 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_67 e) (ec99905_9724_1_67 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9724_1_67 e)

private theorem ec99905_9724_1_72 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9724_1_69 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9724_1_69 e))) (ec99905_9724_1_69 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_9724_1_69 e)

private theorem ec99905_9724_1_73 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_9724_1_69 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9724_1_72 e).1

private theorem ec99905_9724_1_74 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_9724_1_69 e))) (ec99905_9724_1_69 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_9724_1_72 e).2

private theorem ec99905_9724_1_77 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9724_1_22 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_22 e) (ec99905_9724_1_51 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_22 e) (ec99905_9724_1_51 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_9724_1_51 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_22 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_9724_1_51 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_22 e) (ec99905_9724_1_51 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_9724_1_22 e) → @LE.le Real Real.instLE (ec99905_9724_1_22 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_9724_1_51 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_9724_1_22 e) (ec99905_9724_1_51 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_9724_1_22 e) (ec99905_9724_1_51 e)).2

private theorem ec99905_9724_1_83 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_9724_1_53 (ec99905_9724_1_24 e)) (ec99905_9724_1_24 e) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_9724_1_53 (ec99905_9724_1_24 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 10))

private theorem ec99905_9724_1_125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_15 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)

private theorem ec99905_9724_1_126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) ec99905_9724_1_15 (ec99905_9724_1_114 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)

private theorem ec99905_9724_1_128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_15 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e)

private theorem ec99905_9724_1_134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_70 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_9724_1_22 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_9724_1_70 e) (ec99905_9724_1_22 e) (ec99905_9724_1_11 e ec_h0) (ec99905_9724_1_73 e)

private theorem ec99905_9724_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) ec99905_9724_1_6 (ec99905_9724_1_42 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) ec99905_9724_1_6 (ec99905_9724_1_84 e) (ec99905_9724_1_42 e) (ec99905_9724_1_126 e)

private theorem ec99905_9724_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

private theorem ec99905_9724_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_91 (ec99905_9724_1_223 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

private theorem ec99905_9724_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

private theorem ec99905_9724_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6912280094753200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6912280094753200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6912280094753200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)

private theorem ec99905_9724_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_9724_1_224 e)

private theorem ec99905_9724_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_20 ec99905_9724_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_9724_1_20) (Nat.mul n ec99905_9724_1_95) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_230 e ec99905_9724_1_20 ec99905_9724_1_95

private theorem ec99905_9724_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_89 (ec99905_9724_1_220 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_89 (ec99905_9724_1_16 e) (ec99905_9724_1_220 e) (ec99905_9724_1_226 e)

private theorem ec99905_9724_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_86 (ec99905_9724_1_218 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_86 (ec99905_9724_1_67 e) (ec99905_9724_1_218 e) (ec99905_9724_1_242 e)

private theorem ec99905_9724_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_82 (ec99905_9724_1_217 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_82 (ec99905_9724_1_66 e) (ec99905_9724_1_217 e) (ec99905_9724_1_243 e)

private theorem ec99905_9724_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_81 (ec99905_9724_1_216 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_81 (ec99905_9724_1_28 e) (ec99905_9724_1_216 e) (ec99905_9724_1_244 e)

private theorem ec99905_9724_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_29 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_80) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_80 (ec99905_9724_1_29 e) (ec99905_9724_1_215 e) (ec99905_9724_1_245 e)

private theorem ec99905_9724_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_80 (ec99905_9724_1_215 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_80 (ec99905_9724_1_29 e) (ec99905_9724_1_215 e) (ec99905_9724_1_245 e)

private theorem ec99905_9724_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_75 (ec99905_9724_1_213 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_75 (ec99905_9724_1_76 e) (ec99905_9724_1_213 e) (ec99905_9724_1_247 e)

private theorem ec99905_9724_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_68 (ec99905_9724_1_210 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_68 (ec99905_9724_1_90 e) (ec99905_9724_1_210 e) (ec99905_9724_1_248 e)

private theorem ec99905_9724_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) ec99905_9724_1_163 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9724_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_139 ec99905_9724_1_163) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_237 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9724_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) ec99905_9724_1_139 ec99905_9724_1_163 (ec99905_9724_1_236 e (ec99905_9724_1_76 e) ec99905_9724_1_137 (nat_lit 65536) (ec99905_9724_1_228 e ec99905_9724_1_75 (ec99905_9724_1_76 e) (ec99905_9724_1_213 e) (ec99905_9724_1_247 e)))

private theorem ec99905_9724_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_90 e) ec99905_9724_1_136 → @Eq Real (ec99905_9724_1_90 e) (ec99905_9724_1_111 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_186 ec99905_9724_1_136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (ec99905_9724_1_111 e) (ec99905_9724_1_90 e) ec99905_9724_1_186 ec99905_9724_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_9724_1_224 e) (ec99905_9724_1_66 e) (ec99905_9724_1_67 e) ec99905_9724_1_145 ec99905_9724_1_150 (ec99905_9724_1_228 e ec99905_9724_1_82 (ec99905_9724_1_66 e) (ec99905_9724_1_217 e) (ec99905_9724_1_243 e)) (ec99905_9724_1_228 e ec99905_9724_1_86 (ec99905_9724_1_67 e) (ec99905_9724_1_218 e) (ec99905_9724_1_242 e)))

private theorem ec99905_9724_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_92 e) ec99905_9724_1_133 → @Eq Real (ec99905_9724_1_92 e) (ec99905_9724_1_90 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_135 ec99905_9724_1_133) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (ec99905_9724_1_90 e) (ec99905_9724_1_92 e) ec99905_9724_1_135 ec99905_9724_1_133 (ec99905_9724_1_228 e ec99905_9724_1_68 (ec99905_9724_1_90 e) (ec99905_9724_1_210 e) (ec99905_9724_1_248 e))

private theorem ec99905_9724_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_61 (ec99905_9724_1_205 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_61 (ec99905_9724_1_92 e) (ec99905_9724_1_205 e) (ec99905_9724_1_249 e)

private theorem ec99905_9724_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9724_1_92 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_61 (ec99905_9724_1_92 e) (ec99905_9724_1_205 e) (ec99905_9724_1_249 e)

private theorem ec99905_9724_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_92 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_61) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_61 (ec99905_9724_1_92 e) (ec99905_9724_1_205 e) (ec99905_9724_1_249 e)

private theorem ec99905_9724_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_67 e) (ec99905_9724_1_40 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_146 ec99905_9724_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (ec99905_9724_1_40 e) (ec99905_9724_1_67 e) ec99905_9724_1_146 ec99905_9724_1_148 (ec99905_9724_1_236 e (ec99905_9724_1_28 e) ec99905_9724_1_143 (nat_lit 10) (ec99905_9724_1_228 e ec99905_9724_1_81 (ec99905_9724_1_28 e) (ec99905_9724_1_216 e) (ec99905_9724_1_244 e))) (ec99905_9724_1_227 e ec99905_9724_1_86 (ec99905_9724_1_67 e) (ec99905_9724_1_218 e) (ec99905_9724_1_242 e))

private theorem ec99905_9724_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_16 e) ec99905_9724_1_152 → @LE.le Real Real.instLE (ec99905_9724_1_92 e) (ec99905_9724_1_16 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_132 ec99905_9724_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_235 e (ec99905_9724_1_92 e) (ec99905_9724_1_16 e) ec99905_9724_1_132 ec99905_9724_1_152 (ec99905_9724_1_254 e)

private theorem ec99905_9724_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_146 ec99905_9724_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_256 e (ec99905_9724_1_34 e ec99905_9724_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_9724_1_20) (ec99905_9724_1_67 e) (ec99905_9724_1_40 e) (ec99905_9724_1_71 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_9724_1_28 e) (nat_lit 10) ec99905_9724_1_20 (ec99905_9724_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_9724_1_63 e) (ec99905_9724_1_28 e) (ec99905_9724_1_63 e) (ec99905_9724_1_39 e ec99905_9724_1_20 (ec99905_9724_1_63 e) ec99905_9724_1_20 (ec99905_9724_1_63 e) (ec99905_9724_1_33 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_9724_1_20) (ec99905_9724_1_64 e)) (ec99905_9724_1_33 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_9724_1_30 ec99905_9724_1_20 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_9724_1_13)))

private theorem ec99905_9724_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_55 (ec99905_9724_1_203 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_55 (ec99905_9724_1_69 e) (ec99905_9724_1_203 e) (ec99905_9724_1_253 e)

private theorem ec99905_9724_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_55 (ec99905_9724_1_69 e) (ec99905_9724_1_203 e) (ec99905_9724_1_253 e)

private theorem ec99905_9724_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9724_1_69 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_55 (ec99905_9724_1_69 e) (ec99905_9724_1_203 e) (ec99905_9724_1_253 e)

private theorem ec99905_9724_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_185 Bool.false (nat_lit 25599) (ec99905_9724_1_258 e)

private theorem ec99905_9724_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_31 ec99905_9724_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) (Nat.add ec99905_9724_1_130 ec99905_9724_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_234 e (ec99905_9724_1_69 e) ec99905_9724_1_31 ec99905_9724_1_130 ec99905_9724_1_101 (ec99905_9724_1_260 e)

private theorem ec99905_9724_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_78 e) ec99905_9724_1_124 → @Eq Real (ec99905_9724_1_78 e) (ec99905_9724_1_69 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_131 ec99905_9724_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (ec99905_9724_1_69 e) (ec99905_9724_1_78 e) ec99905_9724_1_131 ec99905_9724_1_124 (ec99905_9724_1_261 e)

private theorem ec99905_9724_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9724_1_78 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_52 (ec99905_9724_1_78 e) (ec99905_9724_1_197 e) (ec99905_9724_1_259 e)

private theorem ec99905_9724_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_52 (ec99905_9724_1_78 e) (ec99905_9724_1_197 e) (ec99905_9724_1_259 e)

private theorem ec99905_9724_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_52 (ec99905_9724_1_197 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_52 (ec99905_9724_1_78 e) (ec99905_9724_1_197 e) (ec99905_9724_1_259 e)

private theorem ec99905_9724_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_187 ec99905_9724_1_190) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_187 ec99905_9724_1_190 Bool.false Bool.false (ec99905_9724_1_262 e)

private theorem ec99905_9724_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_28 e) ec99905_9724_1_144 → @LE.le Real Real.instLE (ec99905_9724_1_78 e) (ec99905_9724_1_28 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_127 ec99905_9724_1_144) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_235 e (ec99905_9724_1_78 e) (ec99905_9724_1_28 e) ec99905_9724_1_127 ec99905_9724_1_144 (ec99905_9724_1_265 e)

private theorem ec99905_9724_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_48 ec99905_9724_1_56 (ec99905_9724_1_194 e) (ec99905_9724_1_267 e)

private theorem ec99905_9724_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_48) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_48 ec99905_9724_1_56 (ec99905_9724_1_194 e) (ec99905_9724_1_267 e)

private theorem ec99905_9724_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_48 (ec99905_9724_1_194 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_48 ec99905_9724_1_56 (ec99905_9724_1_194 e) (ec99905_9724_1_267 e)

private theorem ec99905_9724_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9724_1_92 e) (ec99905_9724_1_16 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_132 ec99905_9724_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_257 e (ec99905_9724_1_227 e ec99905_9724_1_89 (ec99905_9724_1_16 e) (ec99905_9724_1_220 e) (ec99905_9724_1_226 e))

private theorem ec99905_9724_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_132 ec99905_9724_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_273 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_9724_1_88 e) (ec99905_9724_1_4 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.ell_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) ((ec99905_9724_1_77 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_70 e) (ec99905_9724_1_22 e) (ec99905_9724_1_73 e) (ec99905_9724_1_11 e ec_h0))))

private theorem ec99905_9724_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_65 ec99905_9724_1_120 → @Eq Real ec99905_9724_1_65 ec99905_9724_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_122 ec99905_9724_1_120) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e ec99905_9724_1_56 ec99905_9724_1_65 ec99905_9724_1_122 ec99905_9724_1_120 (ec99905_9724_1_271 e)

private theorem ec99905_9724_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_65) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_46 ec99905_9724_1_65 (ec99905_9724_1_178 e) (ec99905_9724_1_272 e)

private theorem ec99905_9724_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_46 ec99905_9724_1_65 (ec99905_9724_1_178 e) (ec99905_9724_1_272 e)

private theorem ec99905_9724_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_46 (ec99905_9724_1_178 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_46 ec99905_9724_1_65 (ec99905_9724_1_178 e) (ec99905_9724_1_272 e)

private theorem ec99905_9724_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_238 e ec99905_9724_1_182 Bool.false (nat_lit 25599) (ec99905_9724_1_274 e ec_h0)

private theorem ec99905_9724_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_41 ec99905_9724_1_12 (ec99905_9724_1_167 e) (ec99905_9724_1_278 e)

private theorem ec99905_9724_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_41 ec99905_9724_1_12 (ec99905_9724_1_167 e) (ec99905_9724_1_278 e)

private theorem ec99905_9724_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_41 (ec99905_9724_1_167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_41 ec99905_9724_1_12 (ec99905_9724_1_167 e) (ec99905_9724_1_278 e)

private theorem ec99905_9724_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (ec99905_9724_1_29 e) ec99905_9724_1_140 → @LE.le Real Real.instLE ec99905_9724_1_65 (ec99905_9724_1_29 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_119 ec99905_9724_1_140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_235 e ec99905_9724_1_65 (ec99905_9724_1_29 e) ec99905_9724_1_119 ec99905_9724_1_140 (ec99905_9724_1_276 e)

private theorem ec99905_9724_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9724_1_12)) (Nat.mul (nat_lit 256) ec99905_9724_1_116) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_236 e ec99905_9724_1_12 ec99905_9724_1_116 (nat_lit 256) (ec99905_9724_1_280 e)

private theorem ec99905_9724_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_38 ec99905_9724_1_10 (ec99905_9724_1_157 e) (ec99905_9724_1_282 e)

private theorem ec99905_9724_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_38 (ec99905_9724_1_157 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_38 ec99905_9724_1_10 (ec99905_9724_1_157 e) (ec99905_9724_1_282 e)

private theorem ec99905_9724_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_38) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_38 ec99905_9724_1_10 (ec99905_9724_1_157 e) (ec99905_9724_1_282 e)

private theorem ec99905_9724_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_9724_1_10) (Nat.mul (nat_lit 1) ec99905_9724_1_110) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_230 e ec99905_9724_1_10 ec99905_9724_1_110 (nat_lit 1) (ec99905_9724_1_287 e)

private theorem ec99905_9724_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) ec99905_9724_1_107 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9724_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_121 ec99905_9724_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_235 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9724_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) ec99905_9724_1_121 ec99905_9724_1_107 (ec99905_9724_1_284 e)

private theorem ec99905_9724_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_26 (ec99905_9724_1_154 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_26 ec99905_9724_1_9 (ec99905_9724_1_154 e) (ec99905_9724_1_286 e)

private theorem ec99905_9724_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_26 ec99905_9724_1_9 (ec99905_9724_1_154 e) (ec99905_9724_1_286 e)

private theorem ec99905_9724_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_26) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_26 ec99905_9724_1_9 (ec99905_9724_1_154 e) (ec99905_9724_1_286 e)

private theorem ec99905_9724_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_60 ec99905_9724_1_103 → @Eq Real ec99905_9724_1_10 ec99905_9724_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_112 ec99905_9724_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_233 e ec99905_9724_1_10 ec99905_9724_1_60 ec99905_9724_1_112 ec99905_9724_1_103 (ec99905_9724_1_285 e)

private theorem ec99905_9724_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_76 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9724_1_29 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_142 ec99905_9724_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_9724_1_29 e)) (ec99905_9724_1_76 e) ec99905_9724_1_142 ec99905_9724_1_138 (ec99905_9724_1_236 e (ec99905_9724_1_29 e) ec99905_9724_1_141 (nat_lit 1000) (ec99905_9724_1_228 e ec99905_9724_1_80 (ec99905_9724_1_29 e) (ec99905_9724_1_215 e) (ec99905_9724_1_245 e))) (ec99905_9724_1_227 e ec99905_9724_1_75 (ec99905_9724_1_76 e) (ec99905_9724_1_213 e) (ec99905_9724_1_247 e))

private theorem ec99905_9724_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_142 ec99905_9724_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_294 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_9724_1_24 e) ec99905_9724_1_17 ((by decide +kernel))).2.2.1

private theorem ec99905_9724_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_12 ec99905_9724_1_117 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) (Nat.add ec99905_9724_1_115 ec99905_9724_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_234 e ec99905_9724_1_19 ec99905_9724_1_12 ec99905_9724_1_115 ec99905_9724_1_117 (ec99905_9724_1_288 e)

private theorem ec99905_9724_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_18 ec99905_9724_1_60 (ec99905_9724_1_118 e) (ec99905_9724_1_290 e)

private theorem ec99905_9724_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_18 ec99905_9724_1_60 (ec99905_9724_1_118 e) (ec99905_9724_1_290 e)

private theorem ec99905_9724_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_18 (ec99905_9724_1_118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_18 ec99905_9724_1_60 (ec99905_9724_1_118 e) (ec99905_9724_1_290 e)

private theorem ec99905_9724_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) ec99905_9724_1_164 → @Eq Real ec99905_9724_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_109 ec99905_9724_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_233 e ec99905_9724_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) ec99905_9724_1_109 ec99905_9724_1_164 (ec99905_9724_1_291 e)

private theorem ec99905_9724_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 16777215999)) ec99905_9724_1_181) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_181 Bool.false (nat_lit 16777215999) (ec99905_9724_1_295 e)

private theorem ec99905_9724_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) ec99905_9724_1_0 ec99905_9724_1_43 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_225 e ec99905_9724_1_0 (ec99905_9724_1_87 e) ec99905_9724_1_43 (ec99905_9724_1_299 e)

private theorem ec99905_9724_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (ec99905_9724_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 ec99905_9724_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e ec99905_9724_1_0 (ec99905_9724_1_87 e) ec99905_9724_1_43 (ec99905_9724_1_299 e)

private theorem ec99905_9724_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_9724_1_87 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 ec99905_9724_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e ec99905_9724_1_0 (ec99905_9724_1_87 e) ec99905_9724_1_43 (ec99905_9724_1_299 e)

private theorem ec99905_9724_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_60)) (Nat.mul (nat_lit 100) ec99905_9724_1_104) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_236 e ec99905_9724_1_60 ec99905_9724_1_104 (nat_lit 100) (ec99905_9724_1_297 e)

private theorem ec99905_9724_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) (Nat.mul (nat_lit 595) ec99905_9724_1_103) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_230 e ec99905_9724_1_60 ec99905_9724_1_103 (nat_lit 595) (ec99905_9724_1_298 e)

private theorem ec99905_9724_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) ec99905_9724_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_9724_1_91 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_227 e (nat_lit 1) ec99905_9724_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6912280094753200)) (ec99905_9724_1_302 e)

private theorem ec99905_9724_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_9724_1_20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_9724_1_91 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_228 e (nat_lit 1) ec99905_9724_1_20 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6912280094753200)) (ec99905_9724_1_302 e)

private theorem ec99905_9724_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) ec99905_9724_1_99 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_108 ec99905_9724_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_237 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) ec99905_9724_1_108 ec99905_9724_1_99 (ec99905_9724_1_305 e)

private theorem ec99905_9724_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_183 ec99905_9724_1_200) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_183 ec99905_9724_1_200 Bool.false Bool.false (ec99905_9724_1_301 e)

private theorem ec99905_9724_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) ec99905_9724_1_169 → @Eq Real (ec99905_9724_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_98 ec99905_9724_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_233 e (ec99905_9724_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) ec99905_9724_1_98 ec99905_9724_1_169 (ec99905_9724_1_304 e)

private theorem ec99905_9724_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_9724_1_78 e) (ec99905_9724_1_28 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_127 ec99905_9724_1_144) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_269 e (ec99905_9724_1_227 e ec99905_9724_1_81 (ec99905_9724_1_28 e) (ec99905_9724_1_216 e) (ec99905_9724_1_244 e))

private theorem ec99905_9724_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_127 ec99905_9724_1_144) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_312 e (ec99905_9724_1_134 e ec_h0)

private theorem ec99905_9724_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_90 e) (ec99905_9724_1_111 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_186 ec99905_9724_1_136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_251 e (ec99905_9724_1_227 e ec99905_9724_1_68 (ec99905_9724_1_90 e) (ec99905_9724_1_210 e) (ec99905_9724_1_248 e))

private theorem ec99905_9724_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_20)) (Nat.mul (nat_lit 100) ec99905_9724_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_236 e ec99905_9724_1_20 ec99905_9724_1_96 (nat_lit 100) (ec99905_9724_1_308 e)

private theorem ec99905_9724_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) (Nat.mul (nat_lit 70) ec99905_9724_1_95) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_239 e (nat_lit 70) (ec99905_9724_1_307 e)

private theorem ec99905_9724_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_9724_1_20) (Nat.mul (nat_lit 1048576) ec99905_9724_1_95) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_239 e (nat_lit 1048576) (ec99905_9724_1_307 e)

private theorem ec99905_9724_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 255999)) ec99905_9724_1_177) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_238 e ec99905_9724_1_177 Bool.false (nat_lit 255999) (ec99905_9724_1_313 e ec_h0)

private theorem ec99905_9724_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_186 ec99905_9724_1_136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_314 e (ec99905_9724_1_34 e (ec99905_9724_1_59 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_32 e) ec99905_9724_1_30) (ec99905_9724_1_90 e) (ec99905_9724_1_111 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_9724_1_49 e (ec99905_9724_1_59 e)) (ec99905_9724_1_90 e) (ec99905_9724_1_113 e) (ec99905_9724_1_39 e (ec99905_9724_1_59 e) (ec99905_9724_1_63 e) (ec99905_9724_1_85 e) (ec99905_9724_1_113 e) (ec99905_9724_1_33 e) (ec99905_9724_1_62 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_9724_1_59 e) (ec99905_9724_1_63 e) ec99905_9724_1_20 (ec99905_9724_1_63 e) (ec99905_9724_1_64 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_9724_1_59 e) (ec99905_9724_1_28 e) (ec99905_9724_1_85 e) (ec99905_9724_1_63 e) (ec99905_9724_1_113 e) (ec99905_9724_1_62 e) (ec99905_9724_1_33 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_9724_1_59 e) ec99905_9724_1_20 (ec99905_9724_1_63 e) (ec99905_9724_1_63 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_9724_1_63 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_9724_1_28 e) (ec99905_9724_1_32 e) ec99905_9724_1_30 (ec99905_9724_1_66 e) (ec99905_9724_1_67 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_9724_1_66 e)) (ec99905_9724_1_71 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_9724_1_14 e) ec99905_9724_1_13))

private theorem ec99905_9724_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9724_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add (nat_lit 0) ec99905_9724_1_95) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_237 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_9724_1_20 (nat_lit 0) ec99905_9724_1_95 (ec99905_9724_1_232 e) (ec99905_9724_1_307 e)

private theorem ec99905_9724_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add (nat_lit 0) ec99905_9724_1_95) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_320 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_9724_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) ec99905_9724_1_56 ec99905_9724_1_123 → @Eq Real ec99905_9724_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_97 ec99905_9724_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_231 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_20) ec99905_9724_1_56 ec99905_9724_1_97 ec99905_9724_1_123 (ec99905_9724_1_315 e)

private theorem ec99905_9724_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_92 e) (ec99905_9724_1_90 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_135 ec99905_9724_1_133) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_252 e (ec99905_9724_1_255 e)

private theorem ec99905_9724_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_135 ec99905_9724_1_133) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_323 e (ec99905_9724_1_77 e).2.1

private theorem ec99905_9724_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 1677453161924429)) ec99905_9724_1_100) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_100 Bool.true (nat_lit 1677453161924429) (ec99905_9724_1_321 e)

private theorem ec99905_9724_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_9724_1_16 e) (ec99905_9724_1_87 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_151 ec99905_9724_1_102) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_237 e (ec99905_9724_1_16 e) (ec99905_9724_1_87 e) ec99905_9724_1_151 ec99905_9724_1_102 (ec99905_9724_1_228 e ec99905_9724_1_89 (ec99905_9724_1_16 e) (ec99905_9724_1_220 e) (ec99905_9724_1_226 e)) (ec99905_9724_1_303 e)

private theorem ec99905_9724_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_199) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_199 Bool.false (nat_lit 25599) (ec99905_9724_1_319 e)

private theorem ec99905_9724_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_176) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_176 Bool.false (nat_lit 25599) (ec99905_9724_1_324 e)

private theorem ec99905_9724_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_9724_1_65 (ec99905_9724_1_29 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_119 ec99905_9724_1_140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_283 e (ec99905_9724_1_246 e)

private theorem ec99905_9724_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_119 ec99905_9724_1_140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_329 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_9724_1_58 (ec99905_9724_1_24 e) (ec99905_9724_1_5 e ec_h0).1 ec99905_9724_1_57.1)

private theorem ec99905_9724_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_153 ec99905_9724_1_184) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_229 e ec99905_9724_1_153 ec99905_9724_1_184 Bool.false Bool.false (ec99905_9724_1_238 e ec99905_9724_1_149 Bool.false (nat_lit 25599) (ec99905_9724_1_235 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_66 e) (nat_lit 0) ec99905_9724_1_147 (ec99905_9724_1_232 e) (ec99905_9724_1_227 e ec99905_9724_1_82 (ec99905_9724_1_66 e) (ec99905_9724_1_217 e) (ec99905_9724_1_243 e)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_9724_1_28 e) (ec99905_9724_1_32 e)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_78 e) (ec99905_9724_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_69 e) (ec99905_9724_1_78 e) (ec99905_9724_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_9724_1_78 e) (ec99905_9724_1_69 e) (ec99905_9724_1_74 e))) (ec99905_9724_1_134 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_9724_1_14 e)).1))) (ec99905_9724_1_279 e ec_h0)

private theorem ec99905_9724_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 16777215974399)) ec99905_9724_1_173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_238 e ec99905_9724_1_173 Bool.false (nat_lit 16777215974399) (ec99905_9724_1_330 e ec_h0)

private theorem ec99905_9724_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_175 ec99905_9724_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_229 e ec99905_9724_1_175 ec99905_9724_1_180 Bool.false Bool.false (ec99905_9724_1_332 e ec_h0)

private theorem ec99905_9724_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) (Nat.add ec99905_9724_1_140 ec99905_9724_1_106) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_234 e (ec99905_9724_1_29 e) ec99905_9724_1_9 ec99905_9724_1_140 ec99905_9724_1_106 (ec99905_9724_1_246 e) (ec99905_9724_1_292 e)

private theorem ec99905_9724_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_78 e) (ec99905_9724_1_69 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_131 ec99905_9724_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_264 e (ec99905_9724_1_266 e)

private theorem ec99905_9724_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_131 ec99905_9724_1_124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_335 e (ec99905_9724_1_74 e)

private theorem ec99905_9724_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 255999)) ec99905_9724_1_170) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_170 Bool.false (nat_lit 255999) (ec99905_9724_1_336 e)

private theorem ec99905_9724_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_172 ec99905_9724_1_179) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_172 ec99905_9724_1_179 Bool.false Bool.false (ec99905_9724_1_337 e)

private theorem ec99905_9724_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9724_1_65 ec99905_9724_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_122 ec99905_9724_1_120) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_275 e (ec99905_9724_1_277 e)

private theorem ec99905_9724_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_122 ec99905_9724_1_120) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_339 e ec99905_9724_1_57.2

private theorem ec99905_9724_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 16777215974399)) ec99905_9724_1_166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_166 Bool.false (nat_lit 16777215974399) (ec99905_9724_1_340 e)

private theorem ec99905_9724_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) (Nat.add ec99905_9724_1_130 ec99905_9724_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_263 e (ec99905_9724_1_317 e)

private theorem ec99905_9724_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_9724_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) (Nat.add ec99905_9724_1_115 ec99905_9724_1_117) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_296 e (ec99905_9724_1_281 e)

private theorem ec99905_9724_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9724_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_97 ec99905_9724_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_322 e (ec99905_9724_1_270 e)

private theorem ec99905_9724_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_97 ec99905_9724_1_123) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_344 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_9724_1_56 ec99905_9724_1_20 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))

private theorem ec99905_9724_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9724_1_10 ec99905_9724_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_112 ec99905_9724_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_293 e (ec99905_9724_1_298 e)

private theorem ec99905_9724_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_112 ec99905_9724_1_103) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_346 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_9724_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 16777215974399)) ec99905_9724_1_160) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_160 Bool.false (nat_lit 16777215974399) (ec99905_9724_1_345 e)

private theorem ec99905_9724_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_9724_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_9724_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_121 ec99905_9724_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_289 e (ec99905_9724_1_306 e)

private theorem ec99905_9724_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_121 ec99905_9724_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_349 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_9724_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_158) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_158 Bool.false (nat_lit 25599) (ec99905_9724_1_347 e)

private theorem ec99905_9724_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_9724_1_161) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_161 Bool.false (nat_lit 99) (ec99905_9724_1_350 e)

private theorem ec99905_9724_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_208 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_162 ec99905_9724_1_208) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_162 ec99905_9724_1_208 Bool.false Bool.false (ec99905_9724_1_348 e)

private theorem ec99905_9724_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_159 ec99905_9724_1_204) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_159 ec99905_9724_1_204 Bool.false Bool.false (ec99905_9724_1_351 e)

private theorem ec99905_9724_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_105 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_165 ec99905_9724_1_105) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_165 ec99905_9724_1_105 Bool.false Bool.true (ec99905_9724_1_352 e)

private theorem ec99905_9724_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_9724_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_9724_1_20) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_108 ec99905_9724_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_309 e (ec99905_9724_1_316 e)

private theorem ec99905_9724_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_108 ec99905_9724_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_356 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_9724_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 850)) ec99905_9724_1_155) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_155 Bool.true (nat_lit 850) (ec99905_9724_1_357 e)

private theorem ec99905_9724_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_183 ec99905_9724_1_200) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_310 e (ec99905_9724_1_327 e)

private theorem ec99905_9724_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_156 ec99905_9724_1_168) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_156 ec99905_9724_1_168 Bool.true Bool.false (ec99905_9724_1_358 e)

private theorem ec99905_9724_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_9724_1_76 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_69 e) ec99905_9724_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_139 ec99905_9724_1_163) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_250 e (ec99905_9724_1_342 e)

private theorem ec99905_9724_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_139 ec99905_9724_1_163) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_361 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_9724_1_69 e)).2.1 (ec99905_9724_1_47 e))

private theorem ec99905_9724_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 255999)) ec99905_9724_1_195) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_195 Bool.true (nat_lit 255999) (ec99905_9724_1_362 e)

private theorem ec99905_9724_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_9724_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_9724_1_29 e) ec99905_9724_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_98 ec99905_9724_1_169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_311 e (ec99905_9724_1_334 e)

private theorem ec99905_9724_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_175 ec99905_9724_1_180) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_333 e ec_h0 (ec99905_9724_1_318 e ec_h0)

private theorem ec99905_9724_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_172 ec99905_9724_1_179) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_338 e (ec99905_9724_1_328 e)

private theorem ec99905_9724_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_214 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_202 ec99905_9724_1_214) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_202 ec99905_9724_1_214 Bool.false Bool.false (ec99905_9724_1_366 e)

private theorem ec99905_9724_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_9724_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_9724_1_19 ec99905_9724_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_109 ec99905_9724_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_300 e (ec99905_9724_1_343 e)

private theorem ec99905_9724_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_109 ec99905_9724_1_164) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_368 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec99905_9724_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_9724_1_188) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_238 e ec99905_9724_1_188 Bool.false (nat_lit 25599) (ec99905_9724_1_369 e)

private theorem ec99905_9724_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_165 ec99905_9724_1_105) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_355 e (ec99905_9724_1_325 e)

private theorem ec99905_9724_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_198 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_189 ec99905_9724_1_198) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_189 ec99905_9724_1_198 Bool.true Bool.true (ec99905_9724_1_371 e)

private theorem ec99905_9724_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_187 ec99905_9724_1_190) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_268 e (ec99905_9724_1_370 e)

private theorem ec99905_9724_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_209 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_207 ec99905_9724_1_209) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_207 ec99905_9724_1_209 Bool.false Bool.false (ec99905_9724_1_373 e)

private theorem ec99905_9724_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_156 ec99905_9724_1_168) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_360 e (ec99905_9724_1_341 e)

private theorem ec99905_9724_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_162 ec99905_9724_1_208) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_353 e (ec99905_9724_1_359 e)

private theorem ec99905_9724_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_159 ec99905_9724_1_204) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_354 e (ec99905_9724_1_365 e ec_h0)

private theorem ec99905_9724_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_202 ec99905_9724_1_214) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_367 e (ec99905_9724_1_376 e)

private theorem ec99905_9724_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_189 ec99905_9724_1_198) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_372 e (ec99905_9724_1_375 e)

private theorem ec99905_9724_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_211 ec99905_9724_1_222) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_211 ec99905_9724_1_222 Bool.true Bool.false (ec99905_9724_1_379 e)

private theorem ec99905_9724_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_207 ec99905_9724_1_209) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_374 e (ec99905_9724_1_377 e ec_h0)

private theorem ec99905_9724_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_221 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_219 ec99905_9724_1_221) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_229 e ec99905_9724_1_219 ec99905_9724_1_221 Bool.false Bool.true (ec99905_9724_1_381 e ec_h0)

private theorem ec99905_9724_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_211 ec99905_9724_1_222) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_380 e (ec99905_9724_1_378 e)

private theorem ec99905_9724_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) ec99905_9724_1_241 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_9724_1_224 e) (Nat.add ec99905_9724_1_240 ec99905_9724_1_241) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_9724_1_229 e ec99905_9724_1_240 ec99905_9724_1_241 Bool.true Bool.true (ec99905_9724_1_383 e)

private theorem ec99905_9724_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_4 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_9724_1_50 e ec_h0

private theorem ec99905_9724_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e)) → @LT.lt Real Real.instLT (ec99905_9724_1_4 e) (ec99905_9724_1_84 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_9724_1_84 e) (ec99905_9724_1_4 e) h

private theorem ec99905_9724_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 6912280094753200) ec99905_9724_1_91 (ec99905_9724_1_223 e) (Nat.add ec99905_9724_1_240 ec99905_9724_1_241) (ec99905_9724_1_384 e (ec99905_9724_1_382 e ec_h0 (ec99905_9724_1_229 e ec99905_9724_1_206 ec99905_9724_1_212 Bool.true Bool.false (ec99905_9724_1_229 e ec99905_9724_1_174 ec99905_9724_1_196 Bool.true Bool.true (ec99905_9724_1_238 e ec99905_9724_1_171 Bool.true (nat_lit 25599) (ec99905_9724_1_326 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_9724_1_4 e) (ec99905_9724_1_84 e) (ec99905_9724_1_386 e h) (ec99905_9724_1_385 e ec_h0)))) (ec99905_9724_1_363 e)) (ec99905_9724_1_229 e ec99905_9724_1_193 ec99905_9724_1_201 Bool.false Bool.false (ec99905_9724_1_238 e ec99905_9724_1_191 Bool.false (nat_lit 25599) (ec99905_9724_1_364 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_9724_1_84 e) (ec99905_9724_1_24 e) Bool.false (nat_lit 10) (nat_lit 1) (ec99905_9724_1_83 e) ((by decide +kernel))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 44) ec99905_9724_1_15 (ec99905_9724_1_114 e) (Nat.add ec99905_9724_1_44 ec99905_9724_1_54) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_24 e) (nat_lit 0) (ec99905_9724_1_23 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_9724_1_129 e)) (ec99905_9724_1_128 e (nat_lit 1) (ec99905_9724_1_24 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_9724_1_192 e)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_9724_1_129 e) ec99905_9724_1_44 ec99905_9724_1_54 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_9724_1_129 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_84 e) (nat_lit 0) ec99905_9724_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_9724_1_129 e)) (ec99905_9724_1_125 e ec99905_9724_1_6 (ec99905_9724_1_84 e) (ec99905_9724_1_42 e) (ec99905_9724_1_126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_4 e) (ec99905_9724_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_9724_1_4 e) (ec99905_9724_1_385 e ec_h0)) (ec99905_9724_1_386 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_9724_1_129 e) (ec99905_9724_1_84 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_9724_1_24 e)) ec99905_9724_1_37 ec99905_9724_1_36 (ec99905_9724_1_128 e ec99905_9724_1_6 (ec99905_9724_1_84 e) (ec99905_9724_1_42 e) (ec99905_9724_1_126 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_9724_1_129 e) (ec99905_9724_1_24 e) ec99905_9724_1_25 (nat_lit 10) (ec99905_9724_1_125 e (nat_lit 1) (ec99905_9724_1_24 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_9724_1_192 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_9724_1_84 e) (ec99905_9724_1_24 e) Bool.false (nat_lit 10) (nat_lit 0) (ec99905_9724_1_83 e)))))))) (ec99905_9724_1_331 e ec_h0))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma s_le_ell : 10*(e.s:ℝ) ≤ e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_9724_1_84 e) (ec99905_9724_1_4 e)) (ec99905_9724_1_387 e ec_h0)))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec12990_2926_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec12990_2926_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2926_1_1 e ec_h0).2

private theorem ec12990_2926_1_15 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2926_1_1 e ec_h0).1

private theorem ec12990_2926_1_16 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2926_1_14 e ec_h0).1

private theorem ec12990_2926_1_19 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec12990_2926_1_30 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec12990_2926_1_19 (nat_lit 64)

private theorem ec12990_2926_1_52 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec12990_2926_1_44 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec12990_2926_1_44 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec12990_2926_1_44

private theorem ec12990_2926_1_80 :
    @LE.le Real Real.instLE ec12990_2926_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec12990_2926_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec12990_2926_1_107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_29 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_29 e) ec12990_2926_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_29 e) ec12990_2926_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2926_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_29 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_29 e) → @LE.le Real Real.instLE (ec12990_2926_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_29 e) ec12990_2926_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_2926_1_29 e) ec12990_2926_1_17 ((by decide +kernel))).2

private theorem ec12990_2926_1_108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_32 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_32 e) ec12990_2926_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_32 e) ec12990_2926_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2926_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_32 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_32 e) → @LE.le Real Real.instLE (ec12990_2926_1_32 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_32 e) ec12990_2926_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec12990_2926_1_32 e) ec12990_2926_1_26 ((by decide +kernel))).2

private theorem ec12990_2926_1_131 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_2926_1_127)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_2926_1_127)) ec12990_2926_1_127) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec12990_2926_1_127

private theorem ec12990_2926_1_132 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_2926_1_127) :=
  ec12990_2926_1_131.1

private theorem ec12990_2926_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2926_1_150 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_2926_1_150 e))) (ec12990_2926_1_150 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec12990_2926_1_150 e)

private theorem ec12990_2926_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2926_1_150 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2926_1_156 e).1

private theorem ec12990_2926_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LT.lt Real Real.instLT (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LE.le Real Real.instLE (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LE.le Real Real.instLE (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LE.le Real Real.instLE (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_9 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_9 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)

private theorem ec12990_2926_1_208 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205

private theorem ec12990_2926_1_209 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205

private theorem ec12990_2926_1_211 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 ec12990_2926_1_22 ec12990_2926_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205

private theorem ec12990_2926_1_212 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_210 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec12990_2926_1_210

private theorem ec12990_2926_1_213 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec12990_2926_1_210

private theorem ec12990_2926_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_37 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

private theorem ec12990_2926_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_37 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

private theorem ec12990_2926_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

private theorem ec12990_2926_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) ec12990_2926_1_37 (ec12990_2926_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

private theorem ec12990_2926_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_246 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_246 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_2926_1_246 e)

private theorem ec12990_2926_1_262 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

private theorem ec12990_2926_1_263 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

private theorem ec12990_2926_1_264 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

private theorem ec12990_2926_1_265 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 ec12990_2926_1_59 ec12990_2926_1_256 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

private theorem ec12990_2926_1_266 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec12990_2926_1_261

private theorem ec12990_2926_1_267 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec12990_2926_1_261

private theorem ec12990_2926_1_268 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec12990_2926_1_261

private theorem ec12990_2926_1_269 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec12990_2926_1_261

private theorem ec12990_2926_1_270 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec12990_2926_1_261

private theorem ec12990_2926_1_271 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec12990_2926_1_261

private theorem ec12990_2926_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_55 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

private theorem ec12990_2926_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) ec12990_2926_1_55 (ec12990_2926_1_258 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

private theorem ec12990_2926_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_55 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

private theorem ec12990_2926_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

private theorem ec12990_2926_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2926_1_176 e).1 ((ec12990_2926_1_108 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2926_1_159 e) (ec12990_2926_1_32 e) (ec12990_2926_1_160 e) (ec12990_2926_1_16 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (ec12990_2926_1_9 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec12990_2926_1_14 e ec_h0).2)

private theorem ec12990_2926_1_288 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 ec12990_2926_1_11 ec12990_2926_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 ec12990_2926_1_11 ec12990_2926_1_138 ec12990_2926_1_65 ec12990_2926_1_211

private theorem ec12990_2926_1_296 :
    @LE.le Real Real.instLE ec12990_2926_1_44 ec12990_2926_1_143 :=
  ec12990_2926_1_52 ec12990_2926_1_127 ec12990_2926_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_2926_1_127 ec12990_2926_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec12990_2926_1_127 ec12990_2926_1_27 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec12990_2926_1_143 ec12990_2926_1_127 ec12990_2926_1_131.2)

private theorem ec12990_2926_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) ec12990_2926_1_20 (ec12990_2926_1_206 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_243 e ec12990_2926_1_20 (ec12990_2926_1_42 e) (ec12990_2926_1_206 e) (ec12990_2926_1_244 e)

private theorem ec12990_2926_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

private theorem ec12990_2926_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

private theorem ec12990_2926_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

private theorem ec12990_2926_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_115 (ec12990_2926_1_302 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

private theorem ec12990_2926_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_317 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 ec12990_2926_1_36 ec12990_2926_1_227 :=
  ec12990_2926_1_263 ec12990_2926_1_36 ec12990_2926_1_143 ec12990_2926_1_227 ec12990_2926_1_265

private theorem ec12990_2926_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

private theorem ec12990_2926_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

private theorem ec12990_2926_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

private theorem ec12990_2926_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_109 (ec12990_2926_1_316 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

private theorem ec12990_2926_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) ec12990_2926_1_38 ec12990_2926_1_226 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_277 e ec12990_2926_1_38 (ec12990_2926_1_164 e) ec12990_2926_1_226 (ec12990_2926_1_273 e)

private theorem ec12990_2926_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) ec12990_2926_1_8 ec12990_2926_1_76 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_243 e ec12990_2926_1_8 (ec12990_2926_1_164 e) ec12990_2926_1_76 (ec12990_2926_1_297 e)

private theorem ec12990_2926_1_332 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 ec12990_2926_1_18 ec12990_2926_1_154 :=
  ec12990_2926_1_263 ec12990_2926_1_18 ec12990_2926_1_138 ec12990_2926_1_154 ec12990_2926_1_317

private theorem ec12990_2926_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) ec12990_2926_1_21 ec12990_2926_1_158 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_277 e ec12990_2926_1_21 ec12990_2926_1_138 ec12990_2926_1_158 (ec12990_2926_1_329 e)

private theorem ec12990_2926_1_334 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 ec12990_2926_1_2 ec12990_2926_1_78 :=
  ec12990_2926_1_263 ec12990_2926_1_2 ec12990_2926_1_47 ec12990_2926_1_78 ec12990_2926_1_332

private theorem ec12990_2926_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) ec12990_2926_1_12 ec12990_2926_1_66 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_277 e ec12990_2926_1_12 ec12990_2926_1_47 ec12990_2926_1_66 (ec12990_2926_1_333 e)

private theorem ec12990_2926_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256) ec12990_2926_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_59 (nat_lit 1)) :=
  ec12990_2926_1_262 (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec12990_2926_1_334

private theorem ec12990_2926_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)) ec12990_2926_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_55 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_274 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_2926_1_335 e)

private theorem ec12990_2926_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_102 (ec12990_2926_1_298 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_102 (ec12990_2926_1_150 e) (ec12990_2926_1_298 e) (ec12990_2926_1_308 e)

private theorem ec12990_2926_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_96 (ec12990_2926_1_299 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_96 (ec12990_2926_1_207 e) (ec12990_2926_1_299 e) (ec12990_2926_1_322 e)

private theorem ec12990_2926_1_340 :
    @LT.lt Real Real.instLT ec12990_2926_1_144 ec12990_2926_1_45 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 (Nat.add ec12990_2926_1_74 ec12990_2926_1_60) ec12990_2926_1_144 ec12990_2926_1_45 (Nat.mul (nat_lit 10) ec12990_2926_1_58) (Nat.mul (nat_lit 7) ec12990_2926_1_33) (ec12990_2926_1_212 ec12990_2926_1_138 ec12990_2926_1_58 (nat_lit 10) (ec12990_2926_1_208 ec12990_2926_1_11 ec12990_2926_1_138 ec12990_2926_1_65 ec12990_2926_1_211)) (ec12990_2926_1_213 ec12990_2926_1_27 ec12990_2926_1_33 (nat_lit 7) (ec12990_2926_1_209 (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_2926_1_288)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec12990_2926_1_210 ec12990_2926_1_145 ec12990_2926_1_41 ec12990_2926_1_74 ec12990_2926_1_60 (ec12990_2926_1_213 ec12990_2926_1_138 ec12990_2926_1_57 (nat_lit 100) (ec12990_2926_1_209 ec12990_2926_1_11 ec12990_2926_1_138 ec12990_2926_1_65 ec12990_2926_1_211)) (ec12990_2926_1_212 ec12990_2926_1_27 ec12990_2926_1_40 (nat_lit 70) (ec12990_2926_1_208 (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_2926_1_288)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec12990_2926_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_83 (ec12990_2926_1_295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_83 (ec12990_2926_1_168 e) (ec12990_2926_1_295 e) (ec12990_2926_1_338 e)

private theorem ec12990_2926_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_87 (ec12990_2926_1_294 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_87 (ec12990_2926_1_198 e) (ec12990_2926_1_294 e) (ec12990_2926_1_339 e)

private theorem ec12990_2926_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_77 (ec12990_2926_1_290 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_77 (ec12990_2926_1_48 e) (ec12990_2926_1_290 e) (ec12990_2926_1_341 e)

private theorem ec12990_2926_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_68 (ec12990_2926_1_285 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_68 (ec12990_2926_1_192 e) (ec12990_2926_1_285 e) (ec12990_2926_1_342 e)

private theorem ec12990_2926_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_51 (ec12990_2926_1_275 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_51 ec12990_2926_1_138 (ec12990_2926_1_275 e) (ec12990_2926_1_343 e)

private theorem ec12990_2926_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_54 (ec12990_2926_1_259 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_54 (ec12990_2926_1_9 e) (ec12990_2926_1_259 e) (ec12990_2926_1_344 e)

private theorem ec12990_2926_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)) (ec12990_2926_1_9 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_109 ec12990_2926_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_320 e ec12990_2926_1_54 (ec12990_2926_1_9 e) (ec12990_2926_1_259 e) (ec12990_2926_1_344 e)

private theorem ec12990_2926_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_34 (ec12990_2926_1_257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_34 (ec12990_2926_1_24 e) (ec12990_2926_1_257 e) (ec12990_2926_1_345 e)

private theorem ec12990_2926_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_39 (ec12990_2926_1_251 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_39 (ec12990_2926_1_29 e) (ec12990_2926_1_251 e) (ec12990_2926_1_346 e)

private theorem ec12990_2926_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)) (ec12990_2926_1_29 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_109 ec12990_2926_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_320 e ec12990_2926_1_39 (ec12990_2926_1_29 e) (ec12990_2926_1_251 e) (ec12990_2926_1_346 e)

private theorem ec12990_2926_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_23 (ec12990_2926_1_223 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_23 (ec12990_2926_1_161 e) (ec12990_2926_1_223 e) (ec12990_2926_1_348 e)

private theorem ec12990_2926_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_25 (ec12990_2926_1_215 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_25 ec12990_2926_1_130 (ec12990_2926_1_215 e) (ec12990_2926_1_349 e)

private theorem ec12990_2926_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_4 ec12990_2926_1_67 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_4 (ec12990_2926_1_204 e) ec12990_2926_1_67 (ec12990_2926_1_351 e)

private theorem ec12990_2926_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_13 ec12990_2926_1_71 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_13 (ec12990_2926_1_193 e) ec12990_2926_1_71 (ec12990_2926_1_352 e)

private theorem ec12990_2926_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)) ec12990_2926_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_115 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_306 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461944400)) (ec12990_2926_1_353 e)

private theorem ec12990_2926_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_222 ec12990_2926_1_157) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_310 e ec12990_2926_1_222 ec12990_2926_1_157 Bool.true Bool.true (ec12990_2926_1_315 e ec12990_2926_1_145 ec12990_2926_1_41 ec12990_2926_1_181 ec12990_2926_1_135 (ec12990_2926_1_309 e ec12990_2926_1_138 ec12990_2926_1_174 (nat_lit 100) (ec12990_2926_1_307 e ec12990_2926_1_51 ec12990_2926_1_138 (ec12990_2926_1_275 e) (ec12990_2926_1_343 e))) (ec12990_2926_1_312 e ec12990_2926_1_27 ec12990_2926_1_126 (nat_lit 70) (ec12990_2926_1_355 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2) (ec12990_2926_1_314 e ec12990_2926_1_141 Bool.true (nat_lit 5534023222112865484729) (ec12990_2926_1_315 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (nat_lit 0) ec12990_2926_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_2926_1_304 e)) (ec12990_2926_1_355 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec12990_2926_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_225 ec12990_2926_1_235) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_327 e ec12990_2926_1_225 ec12990_2926_1_235 Bool.false Bool.false (ec12990_2926_1_324 e ec12990_2926_1_219 Bool.false (nat_lit 7) (ec12990_2926_1_323 e ec12990_2926_1_130 (ec12990_2926_1_29 e) ec12990_2926_1_148 ec12990_2926_1_165 (ec12990_2926_1_318 e ec12990_2926_1_25 ec12990_2926_1_130 (ec12990_2926_1_215 e) (ec12990_2926_1_349 e)) (ec12990_2926_1_350 e) (ec12990_2926_1_15 e ec_h0))) (ec12990_2926_1_323 e (ec12990_2926_1_192 e) (ec12990_2926_1_9 e) ec12990_2926_1_179 ec12990_2926_1_172 (ec12990_2926_1_318 e ec12990_2926_1_68 (ec12990_2926_1_192 e) (ec12990_2926_1_285 e) (ec12990_2926_1_342 e)) (ec12990_2926_1_347 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.s_le_ell e ec_h0))

private theorem ec12990_2926_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) ec12990_2926_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_252 ec12990_2926_1_289) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_310 e ec12990_2926_1_252 ec12990_2926_1_289 Bool.true Bool.false (ec12990_2926_1_356 e)

private theorem ec12990_2926_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_2926_1_194 (ec12990_2926_1_164 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) (Nat.add ec12990_2926_1_228 ec12990_2926_1_221) ec12990_2926_1_194 (ec12990_2926_1_164 e) (Nat.add ec12990_2926_1_84 ec12990_2926_1_113) (ec12990_2926_1_63 ec12990_2926_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_2926_1_276 e) ec12990_2926_1_47 ec12990_2926_1_151 ec12990_2926_1_84 ec12990_2926_1_113 (ec12990_2926_1_274 e ec12990_2926_1_12 ec12990_2926_1_47 ec12990_2926_1_66 (ec12990_2926_1_333 e)) (ec12990_2926_1_280 e ec12990_2926_1_138 ec12990_2926_1_103 (nat_lit 64) (ec12990_2926_1_274 e ec12990_2926_1_21 ec12990_2926_1_138 ec12990_2926_1_158 (ec12990_2926_1_329 e)))) (ec12990_2926_1_272 e ec12990_2926_1_38 (ec12990_2926_1_164 e) ec12990_2926_1_226 (ec12990_2926_1_273 e)) (nat_lit 9) ((by decide +kernel)) (ec12990_2926_1_284 e ec12990_2926_1_228 ec12990_2926_1_221 Bool.true Bool.true (ec12990_2926_1_284 e ec12990_2926_1_118 ec12990_2926_1_203 Bool.false Bool.true (ec12990_2926_1_281 e ec12990_2926_1_99 Bool.false (nat_lit 9) (ec12990_2926_1_279 e ec12990_2926_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_88 (nat_lit 0) (ec12990_2926_1_272 e ec12990_2926_1_12 ec12990_2926_1_47 ec12990_2926_1_66 (ec12990_2926_1_333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec12990_2926_1_276 e)) ec12990_2926_1_80)) (ec12990_2926_1_281 e ec12990_2926_1_187 Bool.true (nat_lit 63) (ec12990_2926_1_282 e ec12990_2926_1_144 ec12990_2926_1_45 ec12990_2926_1_112 ec12990_2926_1_93 (ec12990_2926_1_278 e ec12990_2926_1_138 ec12990_2926_1_101 (nat_lit 10) (ec12990_2926_1_272 e ec12990_2926_1_21 ec12990_2926_1_138 ec12990_2926_1_158 (ec12990_2926_1_329 e))) (ec12990_2926_1_280 e ec12990_2926_1_27 ec12990_2926_1_72 (nat_lit 7) (ec12990_2926_1_337 e)) ec12990_2926_1_340))) (ec12990_2926_1_284 e ec12990_2926_1_200 ec12990_2926_1_105 Bool.false Bool.true (ec12990_2926_1_281 e ec12990_2926_1_185 Bool.false (nat_lit 9) (ec12990_2926_1_279 e ec12990_2926_1_46 (ec12990_2926_1_164 e) ec12990_2926_1_95 ec12990_2926_1_116 (ec12990_2926_1_278 e ec12990_2926_1_27 ec12990_2926_1_70 (nat_lit 100000) (ec12990_2926_1_272 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_2926_1_335 e))) (ec12990_2926_1_274 e ec12990_2926_1_38 (ec12990_2926_1_164 e) ec12990_2926_1_226 (ec12990_2926_1_273 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) (Nat.add ec12990_2926_1_177 ec12990_2926_1_171) ec12990_2926_1_46 (ec12990_2926_1_164 e) (Nat.mul (nat_lit 100000) ec12990_2926_1_53) (ec12990_2926_1_43 ec12990_2926_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_2926_1_246 e) ec12990_2926_1_27 ec12990_2926_1_53 (nat_lit 100000) (ec12990_2926_1_241 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_2926_1_331 e))) (ec12990_2926_1_240 e ec12990_2926_1_8 (ec12990_2926_1_164 e) ec12990_2926_1_76 (ec12990_2926_1_297 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec12990_2926_1_246 e) ec12990_2926_1_177 ec12990_2926_1_171 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec12990_2926_1_246 e) ec12990_2926_1_166 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec12990_2926_1_246 e) ec12990_2926_1_44 (ec12990_2926_1_42 e) ec12990_2926_1_73 ec12990_2926_1_94 (ec12990_2926_1_247 e ec12990_2926_1_27 ec12990_2926_1_56 (nat_lit 100) (ec12990_2926_1_240 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_2926_1_331 e))) (ec12990_2926_1_241 e ec12990_2926_1_20 (ec12990_2926_1_42 e) (ec12990_2926_1_206 e) (ec12990_2926_1_244 e)) (ec12990_2926_1_52 ec12990_2926_1_143 (ec12990_2926_1_42 e) ec12990_2926_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec12990_2926_1_130 (ec12990_2926_1_29 e) (ec12990_2926_1_15 e ec_h0) ec12990_2926_1_132)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_2926_1_246 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_2926_1_42 e)) (ec12990_2926_1_164 e) ec12990_2926_1_98 ec12990_2926_1_69 (ec12990_2926_1_247 e (ec12990_2926_1_42 e) ec12990_2926_1_82 (nat_lit 1000) (ec12990_2926_1_240 e ec12990_2926_1_20 (ec12990_2926_1_42 e) (ec12990_2926_1_206 e) (ec12990_2926_1_244 e))) (ec12990_2926_1_241 e ec12990_2926_1_8 (ec12990_2926_1_164 e) ec12990_2926_1_76 (ec12990_2926_1_297 e)) (ec12990_2926_1_107 e).2.1))))) (ec12990_2926_1_281 e ec12990_2926_1_85 Bool.true (nat_lit 999551) (ec12990_2926_1_282 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (nat_lit 0) ec12990_2926_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_2926_1_276 e)) (ec12990_2926_1_337 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec12990_2926_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2926_1_150 e) ec12990_2926_1_50 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2926_1_150 e) ec12990_2926_1_50) (ec12990_2926_1_164 e) ec12990_2926_1_194 (ec12990_2926_1_30 (ec12990_2926_1_150 e) ec12990_2926_1_27 ((ec12990_2926_1_107 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_130 (ec12990_2926_1_29 e) ec12990_2926_1_132 (ec12990_2926_1_15 e ec_h0)))) (ec12990_2926_1_359 e ec_h0)

private theorem ec12990_2926_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_2926_1_50 (ec12990_2926_1_150 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec12990_2926_1_150 e) ec12990_2926_1_50 (ec12990_2926_1_360 e ec_h0)

private theorem ec12990_2926_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_234 ec12990_2926_1_255) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_327 e ec12990_2926_1_234 ec12990_2926_1_255 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_2926_1_29 e)) (ec12990_2926_1_192 e) ec12990_2926_1_169 ec12990_2926_1_178 (ec12990_2926_1_325 e (ec12990_2926_1_29 e) ec12990_2926_1_167 (nat_lit 10) (ec12990_2926_1_318 e ec12990_2926_1_39 (ec12990_2926_1_29 e) (ec12990_2926_1_251 e) (ec12990_2926_1_346 e))) (ec12990_2926_1_320 e ec12990_2926_1_68 (ec12990_2926_1_192 e) (ec12990_2926_1_285 e) (ec12990_2926_1_342 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec12990_2926_1_192 e) (ec12990_2926_1_29 e) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_2926_1_124 (ec12990_2926_1_29 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 10))))) (ec12990_2926_1_326 e (ec12990_2926_1_207 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2926_1_9 e) (ec12990_2926_1_193 e)) ec12990_2926_1_196 ec12990_2926_1_218 (ec12990_2926_1_318 e ec12990_2926_1_96 (ec12990_2926_1_207 e) (ec12990_2926_1_299 e) (ec12990_2926_1_322 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_2926_1_321 e) (ec12990_2926_1_9 e) (ec12990_2926_1_193 e) ec12990_2926_1_172 ec12990_2926_1_134 (ec12990_2926_1_347 e) (ec12990_2926_1_320 e ec12990_2926_1_13 (ec12990_2926_1_193 e) ec12990_2926_1_71 (ec12990_2926_1_352 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec12990_2926_1_9 e) (ec12990_2926_1_193 e)))

private theorem ec12990_2926_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) ec12990_2926_1_283 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_293 ec12990_2926_1_283) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_327 e ec12990_2926_1_293 ec12990_2926_1_283 Bool.false Bool.true (ec12990_2926_1_362 e)

private theorem ec12990_2926_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_239 ec12990_2926_1_250) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_310 e ec12990_2926_1_239 ec12990_2926_1_250 Bool.false Bool.false (ec12990_2926_1_314 e ec12990_2926_1_238 Bool.false (nat_lit 299) (ec12990_2926_1_311 e (ec12990_2926_1_168 e) (ec12990_2926_1_48 e) ec12990_2926_1_191 ec12990_2926_1_183 (ec12990_2926_1_307 e ec12990_2926_1_83 (ec12990_2926_1_168 e) (ec12990_2926_1_295 e) (ec12990_2926_1_338 e)) (ec12990_2926_1_306 e ec12990_2926_1_77 (ec12990_2926_1_48 e) (ec12990_2926_1_290 e) (ec12990_2926_1_341 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec12990_2926_1_159 e) (ec12990_2926_1_32 e) (ec12990_2926_1_16 e ec_h0) (ec12990_2926_1_160 e)))) (ec12990_2926_1_314 e ec12990_2926_1_249 Bool.false (nat_lit 99) (ec12990_2926_1_313 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2926_1_161 e) (ec12990_2926_1_24 e)) (ec12990_2926_1_204 e) ec12990_2926_1_217 ec12990_2926_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec12990_2926_1_304 e) (ec12990_2926_1_161 e) (ec12990_2926_1_24 e) ec12990_2926_1_152 ec12990_2926_1_163 (ec12990_2926_1_307 e ec12990_2926_1_23 (ec12990_2926_1_161 e) (ec12990_2926_1_223 e) (ec12990_2926_1_348 e)) (ec12990_2926_1_307 e ec12990_2926_1_34 (ec12990_2926_1_24 e) (ec12990_2926_1_257 e) (ec12990_2926_1_345 e))) (ec12990_2926_1_306 e ec12990_2926_1_4 (ec12990_2926_1_204 e) ec12990_2926_1_67 (ec12990_2926_1_351 e)) ((ec12990_2926_1_176 e).2.2.2.2.2.2.2.2.2.2.1 (ec12990_2926_1_287 e ec_h0))))

private theorem ec12990_2926_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) ec12990_2926_1_291 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_292 ec12990_2926_1_291) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_310 e ec12990_2926_1_292 ec12990_2926_1_291 Bool.false Bool.true (ec12990_2926_1_364 e ec_h0)

private theorem ec12990_2926_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_140 ec12990_2926_1_147) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_328 e ec12990_2926_1_50 ec12990_2926_1_130 ec12990_2926_1_140 ec12990_2926_1_147 (ec12990_2926_1_325 e ec12990_2926_1_27 ec12990_2926_1_129 (nat_lit 18446744073709551616) (ec12990_2926_1_318 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651808)) (ec12990_2926_1_354 e))) (ec12990_2926_1_320 e ec12990_2926_1_25 ec12990_2926_1_130 (ec12990_2926_1_215 e) (ec12990_2926_1_349 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 ec12990_2926_1_130 ec12990_2926_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec12990_2926_1_130 ec12990_2926_1_50) ec12990_2926_1_143 ec12990_2926_1_194 (ec12990_2926_1_30 ec12990_2926_1_130 ec12990_2926_1_27 ec12990_2926_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 (Nat.add ec12990_2926_1_229 ec12990_2926_1_224) ec12990_2926_1_194 ec12990_2926_1_143 (Nat.add ec12990_2926_1_91 ec12990_2926_1_111) (ec12990_2926_1_64 ec12990_2926_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 ec12990_2926_1_261 ec12990_2926_1_47 ec12990_2926_1_151 ec12990_2926_1_91 ec12990_2926_1_111 (ec12990_2926_1_262 ec12990_2926_1_2 ec12990_2926_1_47 ec12990_2926_1_78 ec12990_2926_1_332) (ec12990_2926_1_269 ec12990_2926_1_138 ec12990_2926_1_104 (nat_lit 64) (ec12990_2926_1_262 ec12990_2926_1_18 ec12990_2926_1_138 ec12990_2926_1_154 ec12990_2926_1_317))) (ec12990_2926_1_264 ec12990_2926_1_36 ec12990_2926_1_143 ec12990_2926_1_227 ec12990_2926_1_265) (nat_lit 9) ((by decide +kernel)) (ec12990_2926_1_268 ec12990_2926_1_229 ec12990_2926_1_224 Bool.true Bool.true (ec12990_2926_1_268 ec12990_2926_1_120 ec12990_2926_1_202 Bool.false Bool.true (ec12990_2926_1_270 ec12990_2926_1_100 Bool.false (nat_lit 9) (ec12990_2926_1_267 ec12990_2926_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_92 (nat_lit 0) (ec12990_2926_1_264 ec12990_2926_1_2 ec12990_2926_1_47 ec12990_2926_1_78 ec12990_2926_1_332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec12990_2926_1_261) ec12990_2926_1_80)) (ec12990_2926_1_270 ec12990_2926_1_186 Bool.true (nat_lit 63) (ec12990_2926_1_266 ec12990_2926_1_144 ec12990_2926_1_45 ec12990_2926_1_110 ec12990_2926_1_89 (ec12990_2926_1_271 ec12990_2926_1_138 ec12990_2926_1_97 (nat_lit 10) (ec12990_2926_1_264 ec12990_2926_1_18 ec12990_2926_1_138 ec12990_2926_1_154 ec12990_2926_1_317)) (ec12990_2926_1_269 ec12990_2926_1_27 ec12990_2926_1_79 (nat_lit 7) ec12990_2926_1_336) ec12990_2926_1_340))) (ec12990_2926_1_268 ec12990_2926_1_201 ec12990_2926_1_106 Bool.false Bool.true (ec12990_2926_1_270 ec12990_2926_1_190 Bool.false (nat_lit 9) (ec12990_2926_1_267 ec12990_2926_1_44 ec12990_2926_1_143 ec12990_2926_1_86 ec12990_2926_1_114 (ec12990_2926_1_271 ec12990_2926_1_27 ec12990_2926_1_75 (nat_lit 100) (ec12990_2926_1_264 (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec12990_2926_1_334)) (ec12990_2926_1_262 ec12990_2926_1_36 ec12990_2926_1_143 ec12990_2926_1_227 ec12990_2926_1_265) ec12990_2926_1_296)) (ec12990_2926_1_270 ec12990_2926_1_90 Bool.true (nat_lit 551) (ec12990_2926_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (nat_lit 0) ec12990_2926_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec12990_2926_1_261) ec12990_2926_1_336 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))))

private theorem ec12990_2926_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.mul (Nat.succ (nat_lit 7)) ec12990_2926_1_214) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_324 e ec12990_2926_1_214 Bool.true (nat_lit 7) (ec12990_2926_1_366 e)

private theorem ec12990_2926_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_133 ec12990_2926_1_199) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_315 e ec12990_2926_1_50 (ec12990_2926_1_150 e) ec12990_2926_1_133 ec12990_2926_1_199 (ec12990_2926_1_309 e ec12990_2926_1_27 ec12990_2926_1_128 (nat_lit 18446744073709551616) (ec12990_2926_1_307 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461944400)) (ec12990_2926_1_353 e))) (ec12990_2926_1_306 e ec12990_2926_1_102 (ec12990_2926_1_150 e) (ec12990_2926_1_298 e) (ec12990_2926_1_308 e)) (ec12990_2926_1_361 e ec_h0)

private theorem ec12990_2926_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.mul (Nat.succ (nat_lit 299)) ec12990_2926_1_232) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_314 e ec12990_2926_1_232 Bool.true (nat_lit 299) (ec12990_2926_1_368 e ec_h0)

private theorem ec12990_2926_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) ec12990_2926_1_254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_236 ec12990_2926_1_254) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_310 e ec12990_2926_1_236 ec12990_2926_1_254 Bool.true Bool.false (ec12990_2926_1_369 e ec_h0)

private theorem ec12990_2926_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_252 ec12990_2926_1_289) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_358 e (ec12990_2926_1_310 e ec12990_2926_1_248 ec12990_2926_1_237 Bool.false Bool.false (ec12990_2926_1_314 e ec12990_2926_1_245 Bool.false (nat_lit 299) (ec12990_2926_1_313 e (ec12990_2926_1_150 e) (ec12990_2926_1_168 e) ec12990_2926_1_195 ec12990_2926_1_188 (ec12990_2926_1_307 e ec12990_2926_1_102 (ec12990_2926_1_150 e) (ec12990_2926_1_298 e) (ec12990_2926_1_308 e)) (ec12990_2926_1_306 e ec12990_2926_1_83 (ec12990_2926_1_168 e) (ec12990_2926_1_295 e) (ec12990_2926_1_338 e)) (ec12990_2926_1_156 e).2)) (ec12990_2926_1_314 e ec12990_2926_1_230 Bool.false (nat_lit 99) (ec12990_2926_1_313 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec12990_2926_1_48 e)) (ec12990_2926_1_161 e) ec12990_2926_1_184 ec12990_2926_1_146 (ec12990_2926_1_309 e (ec12990_2926_1_48 e) ec12990_2926_1_180 (nat_lit 3) (ec12990_2926_1_307 e ec12990_2926_1_77 (ec12990_2926_1_48 e) (ec12990_2926_1_290 e) (ec12990_2926_1_341 e))) (ec12990_2926_1_306 e ec12990_2926_1_23 (ec12990_2926_1_161 e) (ec12990_2926_1_223 e) (ec12990_2926_1_348 e)) (ec12990_2926_1_108 e).2.1)))

private theorem ec12990_2926_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) ec12990_2926_1_330 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_301 ec12990_2926_1_330) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_310 e ec12990_2926_1_301 ec12990_2926_1_330 Bool.true Bool.true (ec12990_2926_1_371 e)

private theorem ec12990_2926_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_220 ec12990_2926_1_216) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_327 e ec12990_2926_1_220 ec12990_2926_1_216 Bool.false Bool.true (ec12990_2926_1_326 e (ec12990_2926_1_193 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_2926_1_29 e)) ec12990_2926_1_139 ec12990_2926_1_173 (ec12990_2926_1_318 e ec12990_2926_1_13 (ec12990_2926_1_193 e) ec12990_2926_1_71 (ec12990_2926_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec12990_2926_1_321 e) (ec12990_2926_1_29 e) ec12990_2926_1_165 (nat_lit 2) (ec12990_2926_1_350 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec12990_2926_1_193 e) (ec12990_2926_1_29 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_2926_1_125 (ec12990_2926_1_29 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))))) (ec12990_2926_1_367 e)

private theorem ec12990_2926_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_293 ec12990_2926_1_283) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_363 e (ec12990_2926_1_373 e)

private theorem ec12990_2926_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_2926_1_207 e) (ec12990_2926_1_198 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_2926_1_207 e) (ec12990_2926_1_198 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) (Nat.add ec12990_2926_1_301 ec12990_2926_1_330) (ec12990_2926_1_372 e (ec12990_2926_1_365 e ec_h0 (ec12990_2926_1_370 e ec_h0 (ec12990_2926_1_314 e ec12990_2926_1_253 Bool.false (nat_lit 99) (ec12990_2926_1_311 e (ec12990_2926_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2926_1_24 e) ec12990_2926_1_149) ec12990_2926_1_142 ec12990_2926_1_231 (ec12990_2926_1_307 e ec12990_2926_1_4 (ec12990_2926_1_204 e) ec12990_2926_1_67 (ec12990_2926_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec12990_2926_1_304 e) (ec12990_2926_1_24 e) ec12990_2926_1_149 ec12990_2926_1_162 ec12990_2926_1_182 (ec12990_2926_1_306 e ec12990_2926_1_34 (ec12990_2926_1_24 e) (ec12990_2926_1_257 e) (ec12990_2926_1_345 e)) (ec12990_2926_1_312 e ec12990_2926_1_138 ec12990_2926_1_175 (nat_lit 1) (ec12990_2926_1_306 e ec12990_2926_1_51 ec12990_2926_1_138 (ec12990_2926_1_275 e) (ec12990_2926_1_343 e)))) (ec12990_2926_1_19 (nat_lit 1) (ec12990_2926_1_198 e) (ec12990_2926_1_9 e) (ec12990_2926_1_287 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) (Nat.add ec12990_2926_1_300 ec12990_2926_1_303) (ec12990_2926_1_198 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_2926_1_9 e)) (ec12990_2926_1_117 ec12990_2926_1_87) (Nat.mul (nat_lit 2) ec12990_2926_1_170) (ec12990_2926_1_320 e ec12990_2926_1_87 (ec12990_2926_1_198 e) (ec12990_2926_1_294 e) (ec12990_2926_1_339 e)) (ec12990_2926_1_325 e (ec12990_2926_1_9 e) ec12990_2926_1_170 (nat_lit 2) (ec12990_2926_1_318 e ec12990_2926_1_54 (ec12990_2926_1_9 e) (ec12990_2926_1_259 e) (ec12990_2926_1_344 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec12990_2926_1_327 e ec12990_2926_1_300 ec12990_2926_1_303 Bool.true Bool.true (ec12990_2926_1_327 e ec12990_2926_1_260 ec12990_2926_1_286 Bool.true Bool.false (ec12990_2926_1_327 e ec12990_2926_1_242 ec12990_2926_1_155 Bool.true Bool.true (ec12990_2926_1_328 e (ec12990_2926_1_198 e) (ec12990_2926_1_207 e) ec12990_2926_1_189 ec12990_2926_1_197 (ec12990_2926_1_318 e ec12990_2926_1_87 (ec12990_2926_1_198 e) (ec12990_2926_1_294 e) (ec12990_2926_1_339 e)) (ec12990_2926_1_320 e ec12990_2926_1_96 (ec12990_2926_1_207 e) (ec12990_2926_1_299 e) (ec12990_2926_1_322 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec12990_2926_1_207 e) (ec12990_2926_1_198 e) h)) (ec12990_2926_1_324 e ec12990_2926_1_136 Bool.true (nat_lit 147573952589676412927) (ec12990_2926_1_328 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (nat_lit 0) ec12990_2926_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec12990_2926_1_321 e)) (ec12990_2926_1_320 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651808)) (ec12990_2926_1_354 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec12990_2926_1_357 e ec_h0)) (ec12990_2926_1_374 e))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma Paths.dial_cap (f : Paths w) (hm : MatSmall e.ℓ M) : (f.dial M).Small e.cap :=
  (f.dial_small hm e.ell_pos.le).mono (by 
                                            exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_2926_1_207 e) (ec12990_2926_1_198 e)) (ec12990_2926_1_375 e ec_h0))))

lemma ideal_bound_s841_oai (f : Paths w) (hm : MatSmall e.ℓ M)
    (hv : ∀ i, VecSmall e.cap (v.η i)) : (v.ideal f M).OpBound e.quota :=
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  Machine.Small.opBound_s841 ⟨hv, f.dial_cap hm,
    fun i a => (f.move_small i a).mono (e.toll_to_quota_s841 hc)⟩ le_rfl

end Demo

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_bound_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_bound_s841_oai
