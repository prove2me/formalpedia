-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:06:27.541706+00:00
-- url     : https://prove2.me/submissions/c5bf7fed-bf52-4ba6-9594-f0930d63bd67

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
import Definitions.hex_27.hex_05.Def_OAIQ841OZ020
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

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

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

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem negate (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (-x) 1 (!s) n d := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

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
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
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

variable {σ : GQ} {g : GL e.B e.Z}

private theorem ec48820_5413_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec48820_5413_1_19 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_14 e ec_h0).2

private theorem ec48820_5413_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_14 e ec_h0).1

private theorem ec48820_5413_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_19 e ec_h0).1

private theorem ec48820_5413_1_22 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec48820_5413_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_19 e ec_h0).2

private theorem ec48820_5413_1_24 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec48820_5413_1_13 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_13 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48820_5413_1_13 e)

private theorem ec48820_5413_1_25 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_13 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48820_5413_1_13 e)

private theorem ec48820_5413_1_26 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec48820_5413_1_6 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec48820_5413_1_6 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec48820_5413_1_6 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec48820_5413_1_6 e)

private theorem ec48820_5413_1_42 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec48820_5413_1_22 (nat_lit 0) (nat_lit 64)

private theorem ec48820_5413_1_56 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_46 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48820_5413_1_46 e)

private theorem ec48820_5413_1_75 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LE.le Real Real.instLE (ec48820_5413_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec48820_5413_1_45 e)

private theorem ec48820_5413_1_88 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec48820_5413_1_67 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec48820_5413_1_67 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec48820_5413_1_67

private theorem ec48820_5413_1_110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LT.lt Real Real.instLT (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_46 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_46 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_46 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec48820_5413_1_46 e) (ec48820_5413_1_13 e)

private theorem ec48820_5413_1_121 :
    @LE.le Real Real.instLE ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec48820_5413_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (ec48820_5413_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec48820_5413_1_23 e ec_h0)

private theorem ec48820_5413_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_46 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec48820_5413_1_46 e) ec48820_5413_1_30 ((by decide +kernel))

private theorem ec48820_5413_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_46 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_46 e) → @LE.le Real Real.instLE (ec48820_5413_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_46 e) ec48820_5413_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_170 e).2

private theorem ec48820_5413_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LE.le Real Real.instLE (ec48820_5413_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_75 e ec48820_5413_1_32 ((by decide +kernel))).2

private theorem ec48820_5413_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_45 e) → @LE.le Real Real.instLE (ec48820_5413_1_45 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_75 e ec48820_5413_1_39 ((by decide +kernel))).2

private theorem ec48820_5413_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_166 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec48820_5413_1_166 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec48820_5413_1_166 e)

private theorem ec48820_5413_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5413_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_173 e).2.1

private theorem ec48820_5413_1_213 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_5413_1_210)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_5413_1_210)) ec48820_5413_1_210) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec48820_5413_1_210

private theorem ec48820_5413_1_216 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_5413_1_210) :=
  ec48820_5413_1_213.1

private theorem ec48820_5413_1_217 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_5413_1_210)) ec48820_5413_1_210 :=
  ec48820_5413_1_213.2

private theorem ec48820_5413_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_5413_1_243 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48820_5413_1_243 e))) (ec48820_5413_1_243 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec48820_5413_1_243 e)

private theorem ec48820_5413_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_5413_1_243 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_254 e).1

private theorem ec48820_5413_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LT.lt Real Real.instLT (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)

private theorem ec48820_5413_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_249 e) → @LE.le Real Real.instLE (ec48820_5413_1_249 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5413_1_13 e) → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5413_1_286 e).2.2.2.2

private theorem ec48820_5413_1_307 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48820_5413_1_210) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec48820_5413_1_41)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec48820_5413_1_210 ec48820_5413_1_41 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec48820_5413_1_360 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338

private theorem ec48820_5413_1_362 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338

private theorem ec48820_5413_1_363 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 ec48820_5413_1_37 ec48820_5413_1_338 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338

private theorem ec48820_5413_1_369 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec48820_5413_1_361

private theorem ec48820_5413_1_372 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_361 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec48820_5413_1_361

private theorem ec48820_5413_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_5413_1_214) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_45 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec48820_5413_1_214 (ec48820_5413_1_45 e) (ec48820_5413_1_20 e ec_h0) ec48820_5413_1_216

private theorem ec48820_5413_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_45 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_214 (ec48820_5413_1_45 e) ec48820_5413_1_216 (ec48820_5413_1_20 e ec_h0)

private theorem ec48820_5413_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_46 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_255 e) (ec48820_5413_1_46 e) (ec48820_5413_1_259 e) (ec48820_5413_1_21 e ec_h0)

private theorem ec48820_5413_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_60 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)

private theorem ec48820_5413_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_47 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)

private theorem ec48820_5413_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) ec48820_5413_1_47 (ec48820_5413_1_397 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)

private theorem ec48820_5413_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) ec48820_5413_1_60 (ec48820_5413_1_396 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)

private theorem ec48820_5413_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_47 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)

private theorem ec48820_5413_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e)

private theorem ec48820_5413_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_60 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)

private theorem ec48820_5413_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e)

private theorem ec48820_5413_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5413_1_423 e)

private theorem ec48820_5413_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_418 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5413_1_418 e)

private theorem ec48820_5413_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5413_1_45 e) ec48820_5413_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_173 e).1 (ec48820_5413_1_387 e ec_h0)

private theorem ec48820_5413_1_456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 ec48820_5413_1_86 ec48820_5413_1_444 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444

private theorem ec48820_5413_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444

private theorem ec48820_5413_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444

private theorem ec48820_5413_1_459 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444

private theorem ec48820_5413_1_460 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec48820_5413_1_455

private theorem ec48820_5413_1_461 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec48820_5413_1_455

private theorem ec48820_5413_1_462 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec48820_5413_1_455

private theorem ec48820_5413_1_463 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec48820_5413_1_455

private theorem ec48820_5413_1_464 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48820_5413_1_455 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec48820_5413_1_455

private theorem ec48820_5413_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5413_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec48820_5413_1_455

private theorem ec48820_5413_1_467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)

private theorem ec48820_5413_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) ec48820_5413_1_81 (ec48820_5413_1_450 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)

private theorem ec48820_5413_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_81 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)

private theorem ec48820_5413_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)

private theorem ec48820_5413_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_81 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)

private theorem ec48820_5413_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_83 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)

private theorem ec48820_5413_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_83 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)

private theorem ec48820_5413_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) ec48820_5413_1_83 (ec48820_5413_1_448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)

private theorem ec48820_5413_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec48820_5413_1_168 e) (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e))) (And (@LE.le Real Real.instLE (ec48820_5413_1_443 e) (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e))) (And (@LE.le Real Real.instLE (ec48820_5413_1_168 e) (ec48820_5413_1_443 e) → @Eq Real (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e)) (ec48820_5413_1_443 e)) (@LE.le Real Real.instLE (ec48820_5413_1_443 e) (ec48820_5413_1_168 e) → @Eq Real (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e)) (ec48820_5413_1_168 e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec48820_5413_1_168 e) (ec48820_5413_1_443 e)

private theorem ec48820_5413_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_469 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_472 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_469 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5413_1_469 e)

private theorem ec48820_5413_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_472 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5413_1_472 e)

private theorem ec48820_5413_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec48820_5413_1_249 e) (ec48820_5413_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_286 e).1 ((ec48820_5413_1_171 e).1 (ec48820_5413_1_407 e ec_h0)) (ec48820_5413_1_167 e ec_h0)

private theorem ec48820_5413_1_505 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 ec48820_5413_1_12 ec48820_5413_1_116 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 ec48820_5413_1_12 ec48820_5413_1_229 ec48820_5413_1_116 ec48820_5413_1_363

private theorem ec48820_5413_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_132 (ec48820_5413_1_511 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)

private theorem ec48820_5413_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1640596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1640596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1640596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)

private theorem ec48820_5413_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1640596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1640596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1640596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_132 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)

private theorem ec48820_5413_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1640596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1640596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1640596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_132 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)

private theorem ec48820_5413_1_519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5413_1_518 e)

private theorem ec48820_5413_1_525 :
    @LE.le Real Real.instLE ec48820_5413_1_67 ec48820_5413_1_232 :=
  ec48820_5413_1_88 ec48820_5413_1_210 ec48820_5413_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec48820_5413_1_210 ec48820_5413_1_67 ec48820_5413_1_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec48820_5413_1_232 ec48820_5413_1_210 ec48820_5413_1_217)

private theorem ec48820_5413_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) ec48820_5413_1_33 (ec48820_5413_1_349 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_421 e ec48820_5413_1_33 (ec48820_5413_1_61 e) (ec48820_5413_1_349 e) (ec48820_5413_1_417 e)

private theorem ec48820_5413_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) ec48820_5413_1_31 (ec48820_5413_1_348 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_424 e ec48820_5413_1_31 (ec48820_5413_1_61 e) (ec48820_5413_1_348 e) (ec48820_5413_1_419 e)

private theorem ec48820_5413_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_5413_1_41) ec48820_5413_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_518 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48820_5413_1_41)) (Nat.mul n ec48820_5413_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_520 e ec48820_5413_1_41 ec48820_5413_1_188

private theorem ec48820_5413_1_543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec48820_5413_1_67 (ec48820_5413_1_61 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_88 ec48820_5413_1_232 (ec48820_5413_1_61 e) ec48820_5413_1_525 (ec48820_5413_1_386 e ec_h0)

private theorem ec48820_5413_1_545 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 ec48820_5413_1_51 ec48820_5413_1_384 :=
  ec48820_5413_1_458 ec48820_5413_1_51 ec48820_5413_1_232 ec48820_5413_1_384 ec48820_5413_1_456

private theorem ec48820_5413_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) ec48820_5413_1_58 ec48820_5413_1_389 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_471 e ec48820_5413_1_58 (ec48820_5413_1_270 e) ec48820_5413_1_389 (ec48820_5413_1_468 e)

private theorem ec48820_5413_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) ec48820_5413_1_50 (ec48820_5413_1_398 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_467 e ec48820_5413_1_50 ec48820_5413_1_229 (ec48820_5413_1_398 e) (ec48820_5413_1_476 e)

private theorem ec48820_5413_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) ec48820_5413_1_5 ec48820_5413_1_117 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_421 e ec48820_5413_1_5 (ec48820_5413_1_270 e) ec48820_5413_1_117 (ec48820_5413_1_528 e)

private theorem ec48820_5413_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) ec48820_5413_1_10 (ec48820_5413_1_300 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_424 e ec48820_5413_1_10 ec48820_5413_1_41 (ec48820_5413_1_300 e) (ec48820_5413_1_529 e)

private theorem ec48820_5413_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_197 (ec48820_5413_1_556 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)

private theorem ec48820_5413_1_559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2656331146614175433140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2656331146614175433140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2656331146614175433140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_197 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)

private theorem ec48820_5413_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2656331146614175433140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2656331146614175433140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2656331146614175433140) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)

private theorem ec48820_5413_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2656331146614175433140) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2656331146614175433140) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2656331146614175433140) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_197 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)

private theorem ec48820_5413_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_560 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5413_1_560 e)

private theorem ec48820_5413_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_184 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)

private theorem ec48820_5413_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064744) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)

private theorem ec48820_5413_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_184 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)

private theorem ec48820_5413_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_184 (ec48820_5413_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)

private theorem ec48820_5413_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5413_1_572 e)

private theorem ec48820_5413_1_580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 ec48820_5413_1_35 ec48820_5413_1_257 :=
  ec48820_5413_1_458 ec48820_5413_1_35 ec48820_5413_1_229 ec48820_5413_1_257 ec48820_5413_1_545

private theorem ec48820_5413_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) ec48820_5413_1_27 ec48820_5413_1_253 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_471 e ec48820_5413_1_27 ec48820_5413_1_229 ec48820_5413_1_253 (ec48820_5413_1_547 e)

private theorem ec48820_5413_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) ec48820_5413_1_40 (ec48820_5413_1_352 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_467 e ec48820_5413_1_40 ec48820_5413_1_66 (ec48820_5413_1_352 e) (ec48820_5413_1_548 e)

private theorem ec48820_5413_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_111 (ec48820_5413_1_502 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_111 ec48820_5413_1_210 (ec48820_5413_1_502 e) (ec48820_5413_1_514 e)

private theorem ec48820_5413_1_587 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 ec48820_5413_1_8 ec48820_5413_1_119 :=
  ec48820_5413_1_458 ec48820_5413_1_8 ec48820_5413_1_66 ec48820_5413_1_119 ec48820_5413_1_580

private theorem ec48820_5413_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) ec48820_5413_1_16 ec48820_5413_1_108 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_471 e ec48820_5413_1_16 ec48820_5413_1_66 ec48820_5413_1_108 (ec48820_5413_1_581 e)

private theorem ec48820_5413_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641298400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641298400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641298400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)

private theorem ec48820_5413_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_238 (ec48820_5413_1_588 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)

private theorem ec48820_5413_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641298400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641298400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641298400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)

private theorem ec48820_5413_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14757395258967641298400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14757395258967641298400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14757395258967641298400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)

private theorem ec48820_5413_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec48820_5413_1_593 e)

private theorem ec48820_5413_1_603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) ec48820_5413_1_1 (ec48820_5413_1_301 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_467 e ec48820_5413_1_1 ec48820_5413_1_41 (ec48820_5413_1_301 e) (ec48820_5413_1_582 e)

private theorem ec48820_5413_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e)) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_83 ec48820_5413_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_475 e ec48820_5413_1_1 ec48820_5413_1_41 (ec48820_5413_1_301 e) (ec48820_5413_1_582 e)

private theorem ec48820_5413_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec48820_5413_1_13 e) (ec48820_5413_1_168 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec48820_5413_1_13 e) ec48820_5413_1_41 (ec48820_5413_1_46 e) (ec48820_5413_1_13 e) (ec48820_5413_1_168 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48820_5413_1_166 e) (ec48820_5413_1_13 e) (ec48820_5413_1_166 e) (ec48820_5413_1_24 e ec48820_5413_1_41 (ec48820_5413_1_166 e) ec48820_5413_1_41 (ec48820_5413_1_166 e) (ec48820_5413_1_25 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec48820_5413_1_41) (ec48820_5413_1_180 e)) (ec48820_5413_1_25 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec48820_5413_1_91 e (ec48820_5413_1_46 e)) (ec48820_5413_1_168 e) (ec48820_5413_1_288 e) (ec48820_5413_1_24 e (ec48820_5413_1_46 e) (ec48820_5413_1_166 e) (ec48820_5413_1_200 e) (ec48820_5413_1_288 e) (ec48820_5413_1_25 e) (ec48820_5413_1_56 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec48820_5413_1_46 e) (ec48820_5413_1_166 e) ec48820_5413_1_41 (ec48820_5413_1_166 e) (ec48820_5413_1_180 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec48820_5413_1_46 e) (ec48820_5413_1_13 e) (ec48820_5413_1_200 e) (ec48820_5413_1_166 e) (ec48820_5413_1_288 e) (ec48820_5413_1_56 e) (ec48820_5413_1_25 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec48820_5413_1_46 e) ec48820_5413_1_41 (ec48820_5413_1_166 e) (ec48820_5413_1_166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec48820_5413_1_166 e))))) (ec48820_5413_1_167 e ec_h0) ((ec48820_5413_1_26 e).2 (ec48820_5413_1_407 e ec_h0))

private theorem ec48820_5413_1_607 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_86 (nat_lit 1)) :=
  ec48820_5413_1_457 (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec48820_5413_1_587

private theorem ec48820_5413_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e)) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_81 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_473 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec48820_5413_1_589 e)

private theorem ec48820_5413_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_82 (ec48820_5413_1_449 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_82 ec48820_5413_1_232 (ec48820_5413_1_449 e) (ec48820_5413_1_585 e)

private theorem ec48820_5413_1_610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)) (ec48820_5413_1_61 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_132 ec48820_5413_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_517 e ec48820_5413_1_52 (ec48820_5413_1_61 e) (ec48820_5413_1_432 e) (ec48820_5413_1_609 e)

private theorem ec48820_5413_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_52 (ec48820_5413_1_432 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_52 (ec48820_5413_1_61 e) (ec48820_5413_1_432 e) (ec48820_5413_1_609 e)

private theorem ec48820_5413_1_612 :
    @LT.lt Real Real.instLT ec48820_5413_1_239 ec48820_5413_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec48820_5413_1_37 ec48820_5413_1_338 (Nat.add ec48820_5413_1_118 ec48820_5413_1_80) ec48820_5413_1_239 ec48820_5413_1_63 (Nat.mul (nat_lit 10) ec48820_5413_1_85) (Nat.mul (nat_lit 7) ec48820_5413_1_49) (ec48820_5413_1_372 ec48820_5413_1_229 ec48820_5413_1_85 (nat_lit 10) (ec48820_5413_1_360 ec48820_5413_1_12 ec48820_5413_1_229 ec48820_5413_1_116 ec48820_5413_1_363)) (ec48820_5413_1_369 ec48820_5413_1_41 ec48820_5413_1_49 (nat_lit 7) (ec48820_5413_1_362 (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48820_5413_1_505)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec48820_5413_1_361 ec48820_5413_1_242 ec48820_5413_1_70 ec48820_5413_1_118 ec48820_5413_1_80 (ec48820_5413_1_369 ec48820_5413_1_229 ec48820_5413_1_87 (nat_lit 100) (ec48820_5413_1_362 ec48820_5413_1_12 ec48820_5413_1_229 ec48820_5413_1_116 ec48820_5413_1_363)) (ec48820_5413_1_372 ec48820_5413_1_41 ec48820_5413_1_53 (nat_lit 70) (ec48820_5413_1_360 (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48820_5413_1_505)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec48820_5413_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) (ec48820_5413_1_245 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_197 ec48820_5413_1_183) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_562 e ec48820_5413_1_183 (ec48820_5413_1_245 e) (ec48820_5413_1_554 e) (ec48820_5413_1_558 e)

private theorem ec48820_5413_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_183 (ec48820_5413_1_554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_183 (ec48820_5413_1_245 e) (ec48820_5413_1_554 e) (ec48820_5413_1_558 e)

private theorem ec48820_5413_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_150 (ec48820_5413_1_541 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_150 (ec48820_5413_1_497 e) (ec48820_5413_1_541 e) (ec48820_5413_1_574 e)

private theorem ec48820_5413_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_38 (ec48820_5413_1_350 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_38 ec48820_5413_1_229 (ec48820_5413_1_350 e) (ec48820_5413_1_611 e)

private theorem ec48820_5413_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) ec48820_5413_1_0 (ec48820_5413_1_297 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_515 e ec48820_5413_1_0 ec48820_5413_1_41 (ec48820_5413_1_297 e) (ec48820_5413_1_616 e)

private theorem ec48820_5413_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_5413_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_132 ec48820_5413_1_0) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_516 e ec48820_5413_1_0 ec48820_5413_1_41 (ec48820_5413_1_297 e) (ec48820_5413_1_616 e)

private theorem ec48820_5413_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_220 (ec48820_5413_1_586 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_220 (ec48820_5413_1_195 e) (ec48820_5413_1_586 e) (ec48820_5413_1_591 e)

private theorem ec48820_5413_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_135 (ec48820_5413_1_536 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_135 (ec48820_5413_1_317 e) (ec48820_5413_1_536 e) (ec48820_5413_1_615 e)

private theorem ec48820_5413_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_153 (ec48820_5413_1_542 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_153 (ec48820_5413_1_385 e) (ec48820_5413_1_542 e) (ec48820_5413_1_614 e)

private theorem ec48820_5413_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_101 (ec48820_5413_1_527 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_101 (ec48820_5413_1_168 e) (ec48820_5413_1_527 e) (ec48820_5413_1_620 e)

private theorem ec48820_5413_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_138 (ec48820_5413_1_526 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_138 (ec48820_5413_1_415 e) (ec48820_5413_1_526 e) (ec48820_5413_1_621 e)

private theorem ec48820_5413_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)) (ec48820_5413_1_65 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_238 ec48820_5413_1_203) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_594 e ec48820_5413_1_203 (ec48820_5413_1_65 e) (ec48820_5413_1_584 e) (ec48820_5413_1_619 e)

private theorem ec48820_5413_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_203 (ec48820_5413_1_584 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_203 (ec48820_5413_1_65 e) (ec48820_5413_1_584 e) (ec48820_5413_1_619 e)

private theorem ec48820_5413_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_89 (ec48820_5413_1_512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_89 (ec48820_5413_1_13 e) (ec48820_5413_1_512 e) (ec48820_5413_1_622 e)

private theorem ec48820_5413_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_114 (ec48820_5413_1_440 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_114 (ec48820_5413_1_443 e) (ec48820_5413_1_440 e) (ec48820_5413_1_623 e)

private theorem ec48820_5413_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_90 (ec48820_5413_1_399 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_90 (ec48820_5413_1_98 e) (ec48820_5413_1_399 e) (ec48820_5413_1_627 e)

private theorem ec48820_5413_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)) (ec48820_5413_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_184 ec48820_5413_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_570 e ec48820_5413_1_55 (ec48820_5413_1_491 e) (ec48820_5413_1_380 e) (ec48820_5413_1_626 e)

private theorem ec48820_5413_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_55 (ec48820_5413_1_380 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_55 (ec48820_5413_1_491 e) (ec48820_5413_1_380 e) (ec48820_5413_1_626 e)

private theorem ec48820_5413_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_174 (ec48820_5413_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_174 (ec48820_5413_1_34 e) (ec48820_5413_1_583 e) (ec48820_5413_1_625 e)

private theorem ec48820_5413_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_57 (ec48820_5413_1_315 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_57 (ec48820_5413_1_168 e) (ec48820_5413_1_315 e) (ec48820_5413_1_628 e)

private theorem ec48820_5413_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_29 ec48820_5413_1_334 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_29 (ec48820_5413_1_45 e) ec48820_5413_1_334 (ec48820_5413_1_630 e)

private theorem ec48820_5413_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_36 (ec48820_5413_1_230 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_36 (ec48820_5413_1_13 e) (ec48820_5413_1_230 e) (ec48820_5413_1_632 e)

private theorem ec48820_5413_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) ec48820_5413_1_3 ec48820_5413_1_106 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_571 e ec48820_5413_1_3 ec48820_5413_1_214 ec48820_5413_1_106 (ec48820_5413_1_633 e)

private theorem ec48820_5413_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_155 (ec48820_5413_1_551 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_155 (ec48820_5413_1_492 e) (ec48820_5413_1_551 e) (ec48820_5413_1_631 e)

private theorem ec48820_5413_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) (ec48820_5413_1_45 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_197 ec48820_5413_1_9) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_562 e ec48820_5413_1_9 (ec48820_5413_1_45 e) ec48820_5413_1_100 (ec48820_5413_1_634 e)

private theorem ec48820_5413_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) ec48820_5413_1_9 ec48820_5413_1_100 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_561 e ec48820_5413_1_9 (ec48820_5413_1_45 e) ec48820_5413_1_100 (ec48820_5413_1_634 e)

private theorem ec48820_5413_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e)) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_184 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_570 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064744)) (ec48820_5413_1_635 e)

private theorem ec48820_5413_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48820_5413_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5413_1_197 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_559 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2656331146614175433140)) (ec48820_5413_1_638 e)

private theorem ec48820_5413_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_124 (ec48820_5413_1_546 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_124 (ec48820_5413_1_274 e) (ec48820_5413_1_546 e) (ec48820_5413_1_636 e)

private theorem ec48820_5413_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_120 (ec48820_5413_1_540 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_120 ec48820_5413_1_229 (ec48820_5413_1_540 e) (ec48820_5413_1_641 e)

private theorem ec48820_5413_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_76 (ec48820_5413_1_534 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_76 (ec48820_5413_1_332 e) (ec48820_5413_1_534 e) (ec48820_5413_1_642 e)

private theorem ec48820_5413_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_59 (ec48820_5413_1_435 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_59 (ec48820_5413_1_499 e) (ec48820_5413_1_435 e) (ec48820_5413_1_643 e)

private theorem ec48820_5413_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_28 (ec48820_5413_1_355 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_28 (ec48820_5413_1_243 e) (ec48820_5413_1_355 e) (ec48820_5413_1_644 e)

private theorem ec48820_5413_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) ec48820_5413_1_2 (ec48820_5413_1_304 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_592 e ec48820_5413_1_2 ec48820_5413_1_41 (ec48820_5413_1_304 e) (ec48820_5413_1_645 e)

private theorem ec48820_5413_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e)) ec48820_5413_1_41 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5413_1_238 ec48820_5413_1_2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_594 e ec48820_5413_1_2 ec48820_5413_1_41 (ec48820_5413_1_304 e) (ec48820_5413_1_645 e)

private theorem ec48820_5413_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec48820_5413_1_69 ec48820_5413_1_214 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_226 ec48820_5413_1_227) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_578 e ec48820_5413_1_69 ec48820_5413_1_214 ec48820_5413_1_226 ec48820_5413_1_227 (ec48820_5413_1_579 e ec48820_5413_1_41 ec48820_5413_1_209 (nat_lit 18446744073709551616) (ec48820_5413_1_573 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064744)) (ec48820_5413_1_635 e))) (ec48820_5413_1_570 e ec48820_5413_1_3 ec48820_5413_1_214 ec48820_5413_1_106 (ec48820_5413_1_633 e))

private theorem ec48820_5413_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_443 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_415 e) (ec48820_5413_1_98 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_305 ec48820_5413_1_410) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_565 e (ec48820_5413_1_443 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_415 e) (ec48820_5413_1_98 e)) ec48820_5413_1_305 ec48820_5413_1_410 (ec48820_5413_1_559 e ec48820_5413_1_114 (ec48820_5413_1_443 e) (ec48820_5413_1_440 e) (ec48820_5413_1_623 e)) (ec48820_5413_1_564 e (ec48820_5413_1_415 e) (ec48820_5413_1_98 e) ec48820_5413_1_322 ec48820_5413_1_290 (ec48820_5413_1_562 e ec48820_5413_1_138 (ec48820_5413_1_415 e) (ec48820_5413_1_526 e) (ec48820_5413_1_621 e)) (ec48820_5413_1_562 e ec48820_5413_1_90 (ec48820_5413_1_98 e) (ec48820_5413_1_399 e) (ec48820_5413_1_627 e)))

private theorem ec48820_5413_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_415 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_45 e) (ec48820_5413_1_385 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_323 ec48820_5413_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_565 e (ec48820_5413_1_415 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_45 e) (ec48820_5413_1_385 e)) ec48820_5413_1_323 ec48820_5413_1_403 (ec48820_5413_1_559 e ec48820_5413_1_138 (ec48820_5413_1_415 e) (ec48820_5413_1_526 e) (ec48820_5413_1_621 e)) (ec48820_5413_1_564 e (ec48820_5413_1_45 e) (ec48820_5413_1_385 e) ec48820_5413_1_235 ec48820_5413_1_329 (ec48820_5413_1_637 e) (ec48820_5413_1_562 e ec48820_5413_1_153 (ec48820_5413_1_385 e) (ec48820_5413_1_542 e) (ec48820_5413_1_614 e)))

private theorem ec48820_5413_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_5413_1_445) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_601 e ec48820_5413_1_445 Bool.false (nat_lit 99) (ec48820_5413_1_600 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec48820_5413_1_65 e)) (ec48820_5413_1_274 e) ec48820_5413_1_364 ec48820_5413_1_339 (ec48820_5413_1_597 e (ec48820_5413_1_65 e) ec48820_5413_1_357 (nat_lit 3) (ec48820_5413_1_590 e ec48820_5413_1_203 (ec48820_5413_1_65 e) (ec48820_5413_1_584 e) (ec48820_5413_1_619 e))) (ec48820_5413_1_594 e ec48820_5413_1_124 (ec48820_5413_1_274 e) (ec48820_5413_1_546 e) (ec48820_5413_1_636 e)) (ec48820_5413_1_171 e).2.1)

private theorem ec48820_5413_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_5413_1_506) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_506 Bool.false (nat_lit 99) (ec48820_5413_1_602 e (ec48820_5413_1_195 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_65 e) (ec48820_5413_1_34 e)) ec48820_5413_1_365 ec48820_5413_1_446 (ec48820_5413_1_590 e ec48820_5413_1_220 (ec48820_5413_1_195 e) (ec48820_5413_1_586 e) (ec48820_5413_1_591 e)) (ec48820_5413_1_596 e (ec48820_5413_1_65 e) (ec48820_5413_1_34 e) ec48820_5413_1_358 ec48820_5413_1_354 (ec48820_5413_1_624 e) (ec48820_5413_1_594 e ec48820_5413_1_174 (ec48820_5413_1_34 e) (ec48820_5413_1_583 e) (ec48820_5413_1_625 e))) ((ec48820_5413_1_110 e).2.2.2.2.2.2.2.2.2.2.1 ((ec48820_5413_1_110 e).1 (ec48820_5413_1_407 e ec_h0) (ec48820_5413_1_167 e ec_h0))))

private theorem ec48820_5413_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_323 ec48820_5413_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_650 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48820_5413_1_45 e) (ec48820_5413_1_385 e))

private theorem ec48820_5413_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_305 ec48820_5413_1_410) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_649 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48820_5413_1_415 e) (ec48820_5413_1_77 e))

private theorem ec48820_5413_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add (nat_lit 0) ec48820_5413_1_280) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5413_1_593 e)) (ec48820_5413_1_647 e)

private theorem ec48820_5413_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add (nat_lit 0) ec48820_5413_1_280) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_655 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec48820_5413_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (ec48820_5413_1_243 e) ec48820_5413_1_292 → @LT.lt Real Real.instLT ec48820_5413_1_69 (ec48820_5413_1_243 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_289 ec48820_5413_1_292) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e ec48820_5413_1_69 (ec48820_5413_1_243 e) ec48820_5413_1_289 ec48820_5413_1_292 (ec48820_5413_1_597 e ec48820_5413_1_41 ec48820_5413_1_278 (nat_lit 18446744073709551616) (ec48820_5413_1_590 e ec48820_5413_1_2 ec48820_5413_1_41 (ec48820_5413_1_304 e) (ec48820_5413_1_645 e)))

private theorem ec48820_5413_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_275 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_374 ec48820_5413_1_275) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_374 ec48820_5413_1_275 Bool.false Bool.true (ec48820_5413_1_563 e ec48820_5413_1_41 (ec48820_5413_1_13 e) ec48820_5413_1_218 ec48820_5413_1_260 (ec48820_5413_1_640 e) (ec48820_5413_1_562 e ec48820_5413_1_36 (ec48820_5413_1_13 e) (ec48820_5413_1_230 e) (ec48820_5413_1_632 e)) (ec48820_5413_1_23 e ec_h0))

private theorem ec48820_5413_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (ec48820_5413_1_65 e) ec48820_5413_1_358 → @LE.le Real Real.instLE (ec48820_5413_1_276 e) (ec48820_5413_1_65 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_265 ec48820_5413_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5413_1_593 e) (ec48820_5413_1_276 e) (ec48820_5413_1_65 e) ec48820_5413_1_265 ec48820_5413_1_358 (ec48820_5413_1_590 e (nat_lit 1) (ec48820_5413_1_276 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14757395258967641298400)) (ec48820_5413_1_646 e))

private theorem ec48820_5413_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (ec48820_5413_1_332 e) ec48820_5413_1_318 → @Eq Real (ec48820_5413_1_332 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_274 e) (ec48820_5413_1_34 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_442 ec48820_5413_1_318) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_600 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_274 e) (ec48820_5413_1_34 e)) (ec48820_5413_1_332 e) ec48820_5413_1_442 ec48820_5413_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec48820_5413_1_593 e) (ec48820_5413_1_274 e) (ec48820_5413_1_34 e) ec48820_5413_1_337 ec48820_5413_1_351 (ec48820_5413_1_590 e ec48820_5413_1_124 (ec48820_5413_1_274 e) (ec48820_5413_1_546 e) (ec48820_5413_1_636 e)) (ec48820_5413_1_590 e ec48820_5413_1_174 (ec48820_5413_1_34 e) (ec48820_5413_1_583 e) (ec48820_5413_1_625 e)))

private theorem ec48820_5413_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_438 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_454 ec48820_5413_1_438) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_569 e ec48820_5413_1_454 ec48820_5413_1_438 Bool.false Bool.false (ec48820_5413_1_653 e)

private theorem ec48820_5413_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_491 e) ec48820_5413_1_41) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_320 ec48820_5413_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec48820_5413_1_572 e) (ec48820_5413_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_491 e) ec48820_5413_1_41) ec48820_5413_1_320 ec48820_5413_1_371 (ec48820_5413_1_573 e ec48820_5413_1_150 (ec48820_5413_1_497 e) (ec48820_5413_1_541 e) (ec48820_5413_1_574 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec48820_5413_1_572 e) (ec48820_5413_1_491 e) ec48820_5413_1_41 ec48820_5413_1_267 ec48820_5413_1_205 (ec48820_5413_1_629 e) (ec48820_5413_1_639 e))

private theorem ec48820_5413_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_320 ec48820_5413_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_662 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec48820_5413_1_491 e) ec48820_5413_1_41)

private theorem ec48820_5413_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 3689348814741910323129)) ec48820_5413_1_294) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_601 e ec48820_5413_1_294 Bool.true (nat_lit 3689348814741910323129) (ec48820_5413_1_656 e)

private theorem ec48820_5413_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_434 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_451 ec48820_5413_1_434) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_599 e ec48820_5413_1_451 ec48820_5413_1_434 Bool.false Bool.false (ec48820_5413_1_651 e)

private theorem ec48820_5413_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_531 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_507 ec48820_5413_1_531) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_599 e ec48820_5413_1_507 ec48820_5413_1_531 Bool.false Bool.true (ec48820_5413_1_652 e ec_h0)

private theorem ec48820_5413_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5413_1_316 (ec48820_5413_1_270 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec48820_5413_1_81 (ec48820_5413_1_450 e) (Nat.add ec48820_5413_1_392 ec48820_5413_1_383) ec48820_5413_1_316 (ec48820_5413_1_270 e) (Nat.add ec48820_5413_1_130 ec48820_5413_1_182) (ec48820_5413_1_99 ec48820_5413_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec48820_5413_1_469 e) ec48820_5413_1_66 ec48820_5413_1_237 ec48820_5413_1_130 ec48820_5413_1_182 (ec48820_5413_1_473 e ec48820_5413_1_16 ec48820_5413_1_66 ec48820_5413_1_108 (ec48820_5413_1_581 e)) (ec48820_5413_1_488 e ec48820_5413_1_229 ec48820_5413_1_147 (nat_lit 64) (ec48820_5413_1_473 e ec48820_5413_1_27 ec48820_5413_1_229 ec48820_5413_1_253 (ec48820_5413_1_547 e)))) (ec48820_5413_1_470 e ec48820_5413_1_58 (ec48820_5413_1_270 e) ec48820_5413_1_389 (ec48820_5413_1_468 e)) (nat_lit 9) ((by decide +kernel)) (ec48820_5413_1_482 e ec48820_5413_1_392 ec48820_5413_1_383 Bool.true Bool.true (ec48820_5413_1_482 e ec48820_5413_1_194 ec48820_5413_1_327 Bool.false Bool.true (ec48820_5413_1_485 e ec48820_5413_1_164 Bool.false (nat_lit 9) (ec48820_5413_1_483 e ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_128 (nat_lit 0) (ec48820_5413_1_470 e ec48820_5413_1_16 ec48820_5413_1_66 ec48820_5413_1_108 (ec48820_5413_1_581 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec48820_5413_1_469 e)) ec48820_5413_1_121)) (ec48820_5413_1_485 e ec48820_5413_1_312 Bool.true (nat_lit 63) (ec48820_5413_1_478 e ec48820_5413_1_239 ec48820_5413_1_63 ec48820_5413_1_178 ec48820_5413_1_127 (ec48820_5413_1_480 e ec48820_5413_1_229 ec48820_5413_1_160 (nat_lit 10) (ec48820_5413_1_470 e ec48820_5413_1_27 ec48820_5413_1_229 ec48820_5413_1_253 (ec48820_5413_1_547 e))) (ec48820_5413_1_488 e ec48820_5413_1_41 ec48820_5413_1_115 (nat_lit 7) (ec48820_5413_1_608 e)) ec48820_5413_1_612))) (ec48820_5413_1_482 e ec48820_5413_1_325 ec48820_5413_1_169 Bool.false Bool.true (ec48820_5413_1_485 e ec48820_5413_1_311 Bool.false (nat_lit 9) (ec48820_5413_1_483 e ec48820_5413_1_72 (ec48820_5413_1_270 e) ec48820_5413_1_144 ec48820_5413_1_181 (ec48820_5413_1_480 e ec48820_5413_1_41 ec48820_5413_1_105 (nat_lit 100000) (ec48820_5413_1_470 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec48820_5413_1_589 e))) (ec48820_5413_1_473 e ec48820_5413_1_58 (ec48820_5413_1_270 e) ec48820_5413_1_389 (ec48820_5413_1_468 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec48820_5413_1_47 (ec48820_5413_1_397 e) (Nat.add ec48820_5413_1_285 ec48820_5413_1_277) ec48820_5413_1_72 (ec48820_5413_1_270 e) (Nat.mul (nat_lit 100000) ec48820_5413_1_79) (ec48820_5413_1_64 ec48820_5413_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5413_1_423 e) ec48820_5413_1_41 ec48820_5413_1_79 (nat_lit 100000) (ec48820_5413_1_416 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec48820_5413_1_549 e))) (ec48820_5413_1_420 e ec48820_5413_1_5 (ec48820_5413_1_270 e) ec48820_5413_1_117 (ec48820_5413_1_528 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5413_1_423 e) ec48820_5413_1_285 ec48820_5413_1_277 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5413_1_423 e) ec48820_5413_1_264 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5413_1_423 e) ec48820_5413_1_67 (ec48820_5413_1_61 e) ec48820_5413_1_113 ec48820_5413_1_131 (ec48820_5413_1_426 e ec48820_5413_1_41 ec48820_5413_1_78 (nat_lit 100) (ec48820_5413_1_420 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec48820_5413_1_549 e))) (ec48820_5413_1_416 e ec48820_5413_1_33 (ec48820_5413_1_61 e) (ec48820_5413_1_349 e) (ec48820_5413_1_417 e)) (ec48820_5413_1_543 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_5413_1_423 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec48820_5413_1_61 e)) (ec48820_5413_1_270 e) ec48820_5413_1_151 ec48820_5413_1_103 (ec48820_5413_1_426 e (ec48820_5413_1_61 e) ec48820_5413_1_129 (nat_lit 1000) (ec48820_5413_1_420 e ec48820_5413_1_33 (ec48820_5413_1_61 e) (ec48820_5413_1_349 e) (ec48820_5413_1_417 e))) (ec48820_5413_1_416 e ec48820_5413_1_5 (ec48820_5413_1_270 e) ec48820_5413_1_117 (ec48820_5413_1_528 e)) (ec48820_5413_1_172 e).2.1))))) (ec48820_5413_1_485 e ec48820_5413_1_133 Bool.true (nat_lit 999551) (ec48820_5413_1_478 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5413_1_469 e)) (ec48820_5413_1_608 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec48820_5413_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5413_1_316 (ec48820_5413_1_272 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 802640) ec48820_5413_1_83 (ec48820_5413_1_448 e) (Nat.add ec48820_5413_1_406 ec48820_5413_1_378) ec48820_5413_1_316 (ec48820_5413_1_272 e) (Nat.add ec48820_5413_1_148 ec48820_5413_1_207) (ec48820_5413_1_97 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec48820_5413_1_472 e) ec48820_5413_1_66 ec48820_5413_1_237 ec48820_5413_1_148 ec48820_5413_1_207 (ec48820_5413_1_475 e ec48820_5413_1_40 ec48820_5413_1_66 (ec48820_5413_1_352 e) (ec48820_5413_1_548 e)) (ec48820_5413_1_481 e ec48820_5413_1_229 ec48820_5413_1_176 (nat_lit 64) (ec48820_5413_1_475 e ec48820_5413_1_50 ec48820_5413_1_229 (ec48820_5413_1_398 e) (ec48820_5413_1_476 e)))) (ec48820_5413_1_474 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec48820_5413_1_603 e)) (nat_lit 9) ((by decide +kernel)) (ec48820_5413_1_487 e ec48820_5413_1_406 ec48820_5413_1_378 Bool.true Bool.true (ec48820_5413_1_487 e ec48820_5413_1_212 ec48820_5413_1_342 Bool.false Bool.true (ec48820_5413_1_477 e ec48820_5413_1_177 Bool.false (nat_lit 9) (ec48820_5413_1_486 e ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_162 (nat_lit 0) (ec48820_5413_1_474 e ec48820_5413_1_40 ec48820_5413_1_66 (ec48820_5413_1_352 e) (ec48820_5413_1_548 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec48820_5413_1_472 e)) ec48820_5413_1_121)) (ec48820_5413_1_477 e ec48820_5413_1_331 Bool.true (nat_lit 63) (ec48820_5413_1_484 e ec48820_5413_1_239 ec48820_5413_1_63 ec48820_5413_1_198 ec48820_5413_1_154 (ec48820_5413_1_489 e ec48820_5413_1_229 ec48820_5413_1_179 (nat_lit 10) (ec48820_5413_1_474 e ec48820_5413_1_50 ec48820_5413_1_229 (ec48820_5413_1_398 e) (ec48820_5413_1_476 e))) (ec48820_5413_1_481 e ec48820_5413_1_41 ec48820_5413_1_143 (nat_lit 7) (ec48820_5413_1_604 e)) ec48820_5413_1_612))) (ec48820_5413_1_487 e ec48820_5413_1_299 ec48820_5413_1_193 Bool.false Bool.true (ec48820_5413_1_477 e ec48820_5413_1_282 Bool.false (nat_lit 9) (ec48820_5413_1_486 e ec48820_5413_1_71 (ec48820_5413_1_272 e) ec48820_5413_1_152 ec48820_5413_1_102 (ec48820_5413_1_489 e ec48820_5413_1_41 ec48820_5413_1_134 (nat_lit 20000) (ec48820_5413_1_474 e ec48820_5413_1_1 ec48820_5413_1_41 (ec48820_5413_1_301 e) (ec48820_5413_1_582 e))) (ec48820_5413_1_475 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec48820_5413_1_603 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 80804) ec48820_5413_1_60 (ec48820_5413_1_396 e) (Nat.add ec48820_5413_1_298 ec48820_5413_1_266) ec48820_5413_1_71 (ec48820_5413_1_272 e) (Nat.mul (nat_lit 20000) ec48820_5413_1_112) (ec48820_5413_1_68 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5413_1_418 e) ec48820_5413_1_41 ec48820_5413_1_112 (nat_lit 20000) (ec48820_5413_1_414 e ec48820_5413_1_10 ec48820_5413_1_41 (ec48820_5413_1_300 e) (ec48820_5413_1_529 e))) (ec48820_5413_1_422 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec48820_5413_1_550 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5413_1_418 e) ec48820_5413_1_298 ec48820_5413_1_266 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5413_1_418 e) ec48820_5413_1_281 Bool.false (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5413_1_418 e) ec48820_5413_1_67 (ec48820_5413_1_61 e) ec48820_5413_1_126 ec48820_5413_1_139 (ec48820_5413_1_428 e ec48820_5413_1_41 ec48820_5413_1_104 (nat_lit 100) (ec48820_5413_1_422 e ec48820_5413_1_10 ec48820_5413_1_41 (ec48820_5413_1_300 e) (ec48820_5413_1_529 e))) (ec48820_5413_1_414 e ec48820_5413_1_31 (ec48820_5413_1_61 e) (ec48820_5413_1_348 e) (ec48820_5413_1_419 e)) (ec48820_5413_1_543 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_5413_1_418 e) (ec48820_5413_1_94 e) (ec48820_5413_1_272 e) ec48820_5413_1_156 ec48820_5413_1_84 (ec48820_5413_1_428 e (ec48820_5413_1_61 e) ec48820_5413_1_137 (nat_lit 200) (ec48820_5413_1_422 e ec48820_5413_1_31 (ec48820_5413_1_61 e) (ec48820_5413_1_348 e) (ec48820_5413_1_419 e))) (ec48820_5413_1_414 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec48820_5413_1_550 e)) (ec48820_5413_1_189 e)))))) (ec48820_5413_1_477 e ec48820_5413_1_158 Bool.true (nat_lit 199551) (ec48820_5413_1_484 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5413_1_472 e)) (ec48820_5413_1_604 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec48820_5413_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_243 e) ec48820_5413_1_69 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_243 e) ec48820_5413_1_69) (ec48820_5413_1_270 e) ec48820_5413_1_316 (ec48820_5413_1_42 (ec48820_5413_1_243 e) ec48820_5413_1_41 ((ec48820_5413_1_172 e).1 (ec48820_5413_1_387 e ec_h0))) (ec48820_5413_1_667 e ec_h0)

private theorem ec48820_5413_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5413_1_69 (ec48820_5413_1_243 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec48820_5413_1_243 e) ec48820_5413_1_69 (ec48820_5413_1_669 e ec_h0)

private theorem ec48820_5413_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_394 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_441 ec48820_5413_1_394) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_577 e ec48820_5413_1_441 ec48820_5413_1_394 Bool.false Bool.false (ec48820_5413_1_663 e)

private theorem ec48820_5413_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_245 e) ec48820_5413_1_69 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_245 e) ec48820_5413_1_69) (ec48820_5413_1_272 e) ec48820_5413_1_316 (ec48820_5413_1_42 (ec48820_5413_1_245 e) ec48820_5413_1_41 (ec48820_5413_1_431 e ec_h0)) (ec48820_5413_1_668 e ec_h0)

private theorem ec48820_5413_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5413_1_69 (ec48820_5413_1_245 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec48820_5413_1_245 e) ec48820_5413_1_69 (ec48820_5413_1_672 e ec_h0)

private theorem ec48820_5413_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5413_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_492 e) ec48820_5413_1_247) (Nat.add ec48820_5413_1_344 ec48820_5413_1_335) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_596 e (ec48820_5413_1_492 e) ec48820_5413_1_247 ec48820_5413_1_344 ec48820_5413_1_335 (ec48820_5413_1_594 e ec48820_5413_1_155 (ec48820_5413_1_492 e) (ec48820_5413_1_551 e) (ec48820_5413_1_631 e)) (ec48820_5413_1_595 e ec48820_5413_1_229 ec48820_5413_1_330 (nat_lit 1) (ec48820_5413_1_594 e ec48820_5413_1_120 ec48820_5413_1_229 (ec48820_5413_1_540 e) (ec48820_5413_1_641 e)))

private theorem ec48820_5413_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_404 ec48820_5413_1_401) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_577 e ec48820_5413_1_404 ec48820_5413_1_401 Bool.false Bool.false (ec48820_5413_1_575 e (ec48820_5413_1_317 e) (ec48820_5413_1_13 e) ec48820_5413_1_306 ec48820_5413_1_284 (ec48820_5413_1_573 e ec48820_5413_1_135 (ec48820_5413_1_317 e) (ec48820_5413_1_536 e) (ec48820_5413_1_615 e)) (ec48820_5413_1_570 e ec48820_5413_1_89 (ec48820_5413_1_13 e) (ec48820_5413_1_512 e) (ec48820_5413_1_622 e)) (@OAI.NumberTheory.Transcendence.Mobile.Layout.s_le_ell e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_5413_1_572 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec48820_5413_1_45 e)) (ec48820_5413_1_317 e) ec48820_5413_1_262 ec48820_5413_1_313 (ec48820_5413_1_579 e (ec48820_5413_1_45 e) ec48820_5413_1_241 (nat_lit 10) (ec48820_5413_1_573 e ec48820_5413_1_29 (ec48820_5413_1_45 e) ec48820_5413_1_334 (ec48820_5413_1_630 e))) (ec48820_5413_1_570 e ec48820_5413_1_135 (ec48820_5413_1_317 e) (ec48820_5413_1_536 e) (ec48820_5413_1_615 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec48820_5413_1_317 e) (ec48820_5413_1_45 e) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48820_5413_1_206 (ec48820_5413_1_45 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 10)))))

private theorem ec48820_5413_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec48820_5413_1_276 e) (ec48820_5413_1_65 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_265 ec48820_5413_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_659 e (ec48820_5413_1_624 e)

private theorem ec48820_5413_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_265 ec48820_5413_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_676 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec48820_5413_1_255 e) (ec48820_5413_1_46 e) (ec48820_5413_1_21 e ec_h0) (ec48820_5413_1_259 e))

private theorem ec48820_5413_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 199)) ec48820_5413_1_433) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_433 Bool.false (nat_lit 199) (ec48820_5413_1_677 e ec_h0)

private theorem ec48820_5413_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_454 ec48820_5413_1_438) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_661 e (ec48820_5413_1_565 e (ec48820_5413_1_385 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec48820_5413_1_245 e))) ec48820_5413_1_328 ec48820_5413_1_343 (ec48820_5413_1_559 e ec48820_5413_1_153 (ec48820_5413_1_385 e) (ec48820_5413_1_542 e) (ec48820_5413_1_614 e)) (ec48820_5413_1_567 e (ec48820_5413_1_245 e) ec48820_5413_1_341 (nat_lit 100) (ec48820_5413_1_559 e ec48820_5413_1_183 (ec48820_5413_1_245 e) (ec48820_5413_1_554 e) (ec48820_5413_1_558 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec48820_5413_1_385 e) (ec48820_5413_1_245 e) Bool.true (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48820_5413_1_231 (ec48820_5413_1_245 e) Bool.true (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec48820_5413_1_210 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))))))

private theorem ec48820_5413_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_530 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_524 ec48820_5413_1_530) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_569 e ec48820_5413_1_524 ec48820_5413_1_530 Bool.false Bool.true (ec48820_5413_1_679 e)

private theorem ec48820_5413_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_376 ec48820_5413_1_252) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_577 e ec48820_5413_1_376 ec48820_5413_1_252 Bool.false Bool.true (ec48820_5413_1_576 e ec48820_5413_1_368 Bool.false (nat_lit 9) (ec48820_5413_1_575 e ec48820_5413_1_214 (ec48820_5413_1_45 e) ec48820_5413_1_222 ec48820_5413_1_250 (ec48820_5413_1_573 e ec48820_5413_1_3 ec48820_5413_1_214 ec48820_5413_1_106 (ec48820_5413_1_633 e)) (ec48820_5413_1_570 e ec48820_5413_1_29 (ec48820_5413_1_45 e) ec48820_5413_1_334 (ec48820_5413_1_630 e)) (ec48820_5413_1_20 e ec_h0))) (ec48820_5413_1_576 e ec48820_5413_1_225 Bool.true (nat_lit 184467440737095516158) (ec48820_5413_1_578 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5413_1_572 e)) (ec48820_5413_1_639 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec48820_5413_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec48820_5413_1_332 e) (ec48820_5413_1_499 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_319 ec48820_5413_1_303) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e (ec48820_5413_1_332 e) (ec48820_5413_1_499 e) ec48820_5413_1_319 ec48820_5413_1_303 (ec48820_5413_1_590 e ec48820_5413_1_76 (ec48820_5413_1_332 e) (ec48820_5413_1_534 e) (ec48820_5413_1_642 e)) (ec48820_5413_1_594 e ec48820_5413_1_59 (ec48820_5413_1_499 e) (ec48820_5413_1_435 e) (ec48820_5413_1_643 e))

private theorem ec48820_5413_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_436 ec48820_5413_1_501) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_577 e ec48820_5413_1_436 ec48820_5413_1_501 Bool.true Bool.false (ec48820_5413_1_681 e ec_h0)

private theorem ec48820_5413_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_374 ec48820_5413_1_275) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_658 e ec_h0 (ec48820_5413_1_568 e ec48820_5413_1_240 Bool.true (nat_lit 664082786653543858176) (ec48820_5413_1_566 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5413_1_560 e)) (ec48820_5413_1_562 e (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2656331146614175433140)) (ec48820_5413_1_638 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec48820_5413_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_518 e) (Nat.add ec48820_5413_1_498 ec48820_5413_1_509) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_523 e ec48820_5413_1_498 ec48820_5413_1_509 Bool.true Bool.false (ec48820_5413_1_523 e ec48820_5413_1_377 ec48820_5413_1_413 Bool.false Bool.true (ec48820_5413_1_522 e ec48820_5413_1_370 Bool.false (nat_lit 3979) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5413_1_518 e) ec48820_5413_1_232 (ec48820_5413_1_61 e) ec48820_5413_1_236 ec48820_5413_1_223 (ec48820_5413_1_516 e ec48820_5413_1_82 ec48820_5413_1_232 (ec48820_5413_1_449 e) (ec48820_5413_1_585 e)) (ec48820_5413_1_610 e) (ec48820_5413_1_386 e ec_h0))) (ec48820_5413_1_523 e ec48820_5413_1_233 ec48820_5413_1_353 Bool.true Bool.true (ec48820_5413_1_522 e ec48820_5413_1_204 Bool.true (nat_lit 398068) (ec48820_5413_1_519 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5413_1_518 e)) (ec48820_5413_1_517 e ec48820_5413_1_0 ec48820_5413_1_41 (ec48820_5413_1_297 e) (ec48820_5413_1_616 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec48820_5413_1_519 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec48820_5413_1_41) ec48820_5413_1_242 ec48820_5413_1_199 ec48820_5413_1_219 (ec48820_5413_1_532 e (nat_lit 69) (ec48820_5413_1_618 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5413_1_518 e) ec48820_5413_1_229 ec48820_5413_1_201 (nat_lit 100) (ec48820_5413_1_517 e ec48820_5413_1_38 ec48820_5413_1_229 (ec48820_5413_1_350 e) (ec48820_5413_1_611 e))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))) (ec48820_5413_1_523 e ec48820_5413_1_388 ec48820_5413_1_453 Bool.false Bool.false (ec48820_5413_1_522 e ec48820_5413_1_379 Bool.false (nat_lit 3979) (ec48820_5413_1_521 e ec48820_5413_1_210 ec48820_5413_1_232 ec48820_5413_1_273 ec48820_5413_1_244 (ec48820_5413_1_516 e ec48820_5413_1_111 ec48820_5413_1_210 (ec48820_5413_1_502 e) (ec48820_5413_1_514 e)) (ec48820_5413_1_517 e ec48820_5413_1_82 ec48820_5413_1_232 (ec48820_5413_1_449 e) (ec48820_5413_1_585 e)) ec48820_5413_1_217)) (ec48820_5413_1_523 e ec48820_5413_1_375 ec48820_5413_1_356 Bool.false Bool.false (ec48820_5413_1_522 e ec48820_5413_1_367 Bool.false (nat_lit 3979) (ec48820_5413_1_521 e ec48820_5413_1_67 ec48820_5413_1_210 ec48820_5413_1_202 ec48820_5413_1_263 (ec48820_5413_1_532 e (nat_lit 100) (ec48820_5413_1_618 e)) (ec48820_5413_1_517 e ec48820_5413_1_111 ec48820_5413_1_210 (ec48820_5413_1_502 e) (ec48820_5413_1_514 e)) ec48820_5413_1_307)) (ec48820_5413_1_522 e ec48820_5413_1_345 Bool.false (nat_lit 19) (ec48820_5413_1_521 e (ec48820_5413_1_94 e) (ec48820_5413_1_272 e) ec48820_5413_1_251 ec48820_5413_1_149 (ec48820_5413_1_520 e (ec48820_5413_1_61 e) ec48820_5413_1_224 (nat_lit 200) (ec48820_5413_1_516 e ec48820_5413_1_52 (ec48820_5413_1_61 e) (ec48820_5413_1_432 e) (ec48820_5413_1_609 e))) (ec48820_5413_1_517 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1640596)) (ec48820_5413_1_617 e)) (ec48820_5413_1_189 e)))))

private theorem ec48820_5413_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_437 ec48820_5413_1_510) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_437 ec48820_5413_1_510 Bool.true Bool.false (ec48820_5413_1_684 e ec_h0)

private theorem ec48820_5413_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec48820_5413_1_242 ec48820_5413_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_336 ec48820_5413_1_296) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e ec48820_5413_1_242 ec48820_5413_1_70 ec48820_5413_1_336 ec48820_5413_1_296 (ec48820_5413_1_597 e ec48820_5413_1_229 ec48820_5413_1_333 (nat_lit 100) (ec48820_5413_1_590 e ec48820_5413_1_120 ec48820_5413_1_229 (ec48820_5413_1_540 e) (ec48820_5413_1_641 e))) (ec48820_5413_1_595 e ec48820_5413_1_41 ec48820_5413_1_280 (nat_lit 70) (ec48820_5413_1_647 e))

private theorem ec48820_5413_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_336 ec48820_5413_1_296) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_687 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec48820_5413_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_332 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_274 e) (ec48820_5413_1_34 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_442 ec48820_5413_1_318) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_660 e (ec48820_5413_1_594 e ec48820_5413_1_76 (ec48820_5413_1_332 e) (ec48820_5413_1_534 e) (ec48820_5413_1_642 e))

private theorem ec48820_5413_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_442 ec48820_5413_1_318) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_689 e ((ec48820_5413_1_302 e).2.2.2.2.2.2.1 (ec48820_5413_1_504 e ec_h0))

private theorem ec48820_5413_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_441 ec48820_5413_1_394) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_671 e (ec48820_5413_1_575 e (ec48820_5413_1_168 e) (ec48820_5413_1_491 e) ec48820_5413_1_287 ec48820_5413_1_267 (ec48820_5413_1_573 e ec48820_5413_1_101 (ec48820_5413_1_168 e) (ec48820_5413_1_527 e) (ec48820_5413_1_620 e)) (ec48820_5413_1_629 e) (ec48820_5413_1_479 e).1)

private theorem ec48820_5413_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_314 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_429 ec48820_5413_1_314) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_599 e ec48820_5413_1_429 ec48820_5413_1_314 Bool.true Bool.true (ec48820_5413_1_688 e)

private theorem ec48820_5413_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_226 ec48820_5413_1_227) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_648 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 ec48820_5413_1_214 ec48820_5413_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec48820_5413_1_214 ec48820_5413_1_69) ec48820_5413_1_232 ec48820_5413_1_316 (ec48820_5413_1_42 ec48820_5413_1_214 ec48820_5413_1_41 ec48820_5413_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 6640) ec48820_5413_1_86 ec48820_5413_1_444 (Nat.add ec48820_5413_1_393 ec48820_5413_1_382) ec48820_5413_1_316 ec48820_5413_1_232 (Nat.add ec48820_5413_1_125 ec48820_5413_1_185) (ec48820_5413_1_95 ec48820_5413_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 ec48820_5413_1_455 ec48820_5413_1_66 ec48820_5413_1_237 ec48820_5413_1_125 ec48820_5413_1_185 (ec48820_5413_1_457 ec48820_5413_1_8 ec48820_5413_1_66 ec48820_5413_1_119 ec48820_5413_1_580) (ec48820_5413_1_466 ec48820_5413_1_229 ec48820_5413_1_161 (nat_lit 64) (ec48820_5413_1_457 ec48820_5413_1_35 ec48820_5413_1_229 ec48820_5413_1_257 ec48820_5413_1_545))) (ec48820_5413_1_459 ec48820_5413_1_51 ec48820_5413_1_232 ec48820_5413_1_384 ec48820_5413_1_456) (nat_lit 9) ((by decide +kernel)) (ec48820_5413_1_460 ec48820_5413_1_393 ec48820_5413_1_382 Bool.true Bool.true (ec48820_5413_1_460 ec48820_5413_1_196 ec48820_5413_1_326 Bool.false Bool.true (ec48820_5413_1_464 ec48820_5413_1_157 Bool.false (nat_lit 9) (ec48820_5413_1_461 ec48820_5413_1_66 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_140 (nat_lit 0) (ec48820_5413_1_459 ec48820_5413_1_8 ec48820_5413_1_66 ec48820_5413_1_119 ec48820_5413_1_580) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec48820_5413_1_455) ec48820_5413_1_121)) (ec48820_5413_1_464 ec48820_5413_1_310 Bool.true (nat_lit 63) (ec48820_5413_1_462 ec48820_5413_1_239 ec48820_5413_1_63 ec48820_5413_1_186 ec48820_5413_1_123 (ec48820_5413_1_463 ec48820_5413_1_229 ec48820_5413_1_159 (nat_lit 10) (ec48820_5413_1_459 ec48820_5413_1_35 ec48820_5413_1_229 ec48820_5413_1_257 ec48820_5413_1_545)) (ec48820_5413_1_466 ec48820_5413_1_41 ec48820_5413_1_109 (nat_lit 7) ec48820_5413_1_607) ec48820_5413_1_612))) (ec48820_5413_1_460 ec48820_5413_1_324 ec48820_5413_1_165 Bool.false Bool.true (ec48820_5413_1_464 ec48820_5413_1_309 Bool.false (nat_lit 9) (ec48820_5413_1_461 ec48820_5413_1_67 ec48820_5413_1_232 ec48820_5413_1_136 ec48820_5413_1_175 (ec48820_5413_1_463 ec48820_5413_1_41 ec48820_5413_1_107 (nat_lit 100) (ec48820_5413_1_459 (nat_lit 1) ec48820_5413_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec48820_5413_1_587)) (ec48820_5413_1_457 ec48820_5413_1_51 ec48820_5413_1_232 ec48820_5413_1_384 ec48820_5413_1_456) ec48820_5413_1_525)) (ec48820_5413_1_464 ec48820_5413_1_141 Bool.true (nat_lit 551) (ec48820_5413_1_462 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5413_1_41 (nat_lit 0) ec48820_5413_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec48820_5413_1_455) ec48820_5413_1_607 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))))

private theorem ec48820_5413_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_246 ec48820_5413_1_340) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_566 e ec48820_5413_1_69 (ec48820_5413_1_245 e) ec48820_5413_1_246 ec48820_5413_1_340 (ec48820_5413_1_567 e ec48820_5413_1_41 ec48820_5413_1_218 (nat_lit 18446744073709551616) (ec48820_5413_1_640 e)) (ec48820_5413_1_613 e) (ec48820_5413_1_673 e ec_h0)

private theorem ec48820_5413_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_5413_1_496) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_496 Bool.false (nat_lit 99) (ec48820_5413_1_690 e ec_h0)

private theorem ec48820_5413_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_508 ec48820_5413_1_493) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_577 e ec48820_5413_1_508 ec48820_5413_1_493 Bool.false Bool.true (ec48820_5413_1_691 e)

private theorem ec48820_5413_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec48820_5413_1_69 (ec48820_5413_1_243 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_289 ec48820_5413_1_292) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_657 e (ec48820_5413_1_594 e ec48820_5413_1_28 (ec48820_5413_1_243 e) (ec48820_5413_1_355 e) (ec48820_5413_1_644 e))

private theorem ec48820_5413_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec48820_5413_1_276 e) (ec48820_5413_1_243 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_295 ec48820_5413_1_271) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_600 e (ec48820_5413_1_243 e) (ec48820_5413_1_276 e) ec48820_5413_1_295 ec48820_5413_1_271 (ec48820_5413_1_590 e ec48820_5413_1_28 (ec48820_5413_1_243 e) (ec48820_5413_1_355 e) (ec48820_5413_1_644 e)) (ec48820_5413_1_594 e (nat_lit 1) (ec48820_5413_1_276 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14757395258967641298400)) (ec48820_5413_1_646 e))

private theorem ec48820_5413_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_295 ec48820_5413_1_271) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_698 e (ec48820_5413_1_254 e).2

private theorem ec48820_5413_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.mul (Nat.succ (nat_lit 9)) ec48820_5413_1_359) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_576 e ec48820_5413_1_359 Bool.true (nat_lit 9) (ec48820_5413_1_693 e)

private theorem ec48820_5413_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.mul (Nat.succ (nat_lit 35)) ec48820_5413_1_408) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_568 e ec48820_5413_1_408 Bool.true (nat_lit 35) (ec48820_5413_1_694 e ec_h0)

private theorem ec48820_5413_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_430 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_500 ec48820_5413_1_430) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_599 e ec48820_5413_1_500 ec48820_5413_1_430 Bool.false Bool.true (ec48820_5413_1_695 e ec_h0)

private theorem ec48820_5413_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_391 ec48820_5413_1_465) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_569 e ec48820_5413_1_391 ec48820_5413_1_465 Bool.false Bool.false (ec48820_5413_1_563 e (ec48820_5413_1_98 e) (ec48820_5413_1_45 e) ec48820_5413_1_293 ec48820_5413_1_235 (ec48820_5413_1_559 e ec48820_5413_1_90 (ec48820_5413_1_98 e) (ec48820_5413_1_399 e) (ec48820_5413_1_627 e)) (ec48820_5413_1_637 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.log_cardB e)) (ec48820_5413_1_654 e)

private theorem ec48820_5413_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_400 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_373 ec48820_5413_1_400) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_577 e ec48820_5413_1_373 ec48820_5413_1_400 Bool.true Bool.false (ec48820_5413_1_700 e)

private theorem ec48820_5413_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 199)) ec48820_5413_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_601 e ec48820_5413_1_395 Bool.false (nat_lit 199) (ec48820_5413_1_699 e)

private theorem ec48820_5413_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_503 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_412 ec48820_5413_1_503) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_412 ec48820_5413_1_503 Bool.true Bool.true (ec48820_5413_1_701 e ec_h0)

private theorem ec48820_5413_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_402 ec48820_5413_1_513) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_599 e ec48820_5413_1_402 ec48820_5413_1_513 Bool.false Bool.false (ec48820_5413_1_705 e)

private theorem ec48820_5413_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec48820_5413_1_499 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_492 e) ec48820_5413_1_247) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_308 ec48820_5413_1_439) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_598 e (ec48820_5413_1_499 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5413_1_492 e) ec48820_5413_1_247) ec48820_5413_1_308 ec48820_5413_1_439 (ec48820_5413_1_590 e ec48820_5413_1_59 (ec48820_5413_1_499 e) (ec48820_5413_1_435 e) (ec48820_5413_1_643 e)) (ec48820_5413_1_674 e)

private theorem ec48820_5413_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec48820_5413_1_61 e) (ec48820_5413_1_381 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1640596) ec48820_5413_1_132 (ec48820_5413_1_511 e) (Nat.add ec48820_5413_1_498 ec48820_5413_1_509) (ec48820_5413_1_61 e) (ec48820_5413_1_381 e) ec48820_5413_1_223 (Nat.add ec48820_5413_1_163 ec48820_5413_1_221) (ec48820_5413_1_610 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec48820_5413_1_518 e) (ec48820_5413_1_272 e) ec48820_5413_1_234 ec48820_5413_1_163 ec48820_5413_1_221 (ec48820_5413_1_516 e (nat_lit 1) (ec48820_5413_1_272 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1640596)) (ec48820_5413_1_617 e)) (ec48820_5413_1_520 e ec48820_5413_1_229 ec48820_5413_1_208 (nat_lit 5) (ec48820_5413_1_516 e ec48820_5413_1_38 ec48820_5413_1_229 (ec48820_5413_1_350 e) (ec48820_5413_1_611 e)))) (nat_lit 19) ((by decide +kernel)) (ec48820_5413_1_685 e ec_h0)

private theorem ec48820_5413_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_269 e) (ec48820_5413_1_45 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5413_1_269 e) (ec48820_5413_1_45 e)) (ec48820_5413_1_381 e) (ec48820_5413_1_61 e) (ec48820_5413_1_22 (nat_lit 5) (nat_lit 0) (ec48820_5413_1_245 e) (ec48820_5413_1_45 e) (ec48820_5413_1_431 e ec_h0)) (ec48820_5413_1_709 e ec_h0)

private theorem ec48820_5413_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec48820_5413_1_45 e) (ec48820_5413_1_269 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec48820_5413_1_269 e) (ec48820_5413_1_45 e) (ec48820_5413_1_710 e ec_h0)

private theorem ec48820_5413_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_451 ec48820_5413_1_434) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_665 e (ec48820_5413_1_678 e ec_h0)

private theorem ec48820_5413_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_373 ec48820_5413_1_400) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_704 e (ec48820_5413_1_575 e (ec48820_5413_1_13 e) (ec48820_5413_1_168 e) ec48820_5413_1_283 ec48820_5413_1_291 (ec48820_5413_1_573 e ec48820_5413_1_89 (ec48820_5413_1_13 e) (ec48820_5413_1_512 e) (ec48820_5413_1_622 e)) (ec48820_5413_1_570 e ec48820_5413_1_101 (ec48820_5413_1_168 e) (ec48820_5413_1_527 e) (ec48820_5413_1_620 e)) (ec48820_5413_1_606 e ec_h0))

private theorem ec48820_5413_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_248 ec48820_5413_1_346) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_566 e (ec48820_5413_1_45 e) (ec48820_5413_1_269 e) ec48820_5413_1_248 ec48820_5413_1_346 (ec48820_5413_1_559 e ec48820_5413_1_9 (ec48820_5413_1_45 e) ec48820_5413_1_100 (ec48820_5413_1_634 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5413_1_560 e) (ec48820_5413_1_245 e) ec48820_5413_1_340 (nat_lit 32) (ec48820_5413_1_613 e)) (ec48820_5413_1_711 e ec_h0)

private theorem ec48820_5413_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_429 ec48820_5413_1_314) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_692 e (ec48820_5413_1_664 e)

private theorem ec48820_5413_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_436 ec48820_5413_1_501) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_683 e ec_h0 (ec48820_5413_1_675 e ec_h0)

private theorem ec48820_5413_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.mul (Nat.succ (nat_lit 1)) ec48820_5413_1_411) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_568 e ec48820_5413_1_411 Bool.true (nat_lit 1) (ec48820_5413_1_714 e ec_h0)

private theorem ec48820_5413_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_537 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_490 ec48820_5413_1_537) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5413_1_599 e ec48820_5413_1_490 ec48820_5413_1_537 Bool.true Bool.false (ec48820_5413_1_715 e)

private theorem ec48820_5413_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) ec48820_5413_1_539 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_533 ec48820_5413_1_539) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_577 e ec48820_5413_1_533 ec48820_5413_1_539 Bool.true Bool.true (ec48820_5413_1_716 e ec_h0)

private theorem ec48820_5413_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_289 ec48820_5413_1_292) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_697 e (ec48820_5413_1_670 e ec_h0)

private theorem ec48820_5413_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 199)) ec48820_5413_1_405) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_405 Bool.true (nat_lit 199) (ec48820_5413_1_720 e ec_h0)

private theorem ec48820_5413_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_535 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_409 ec48820_5413_1_535) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_599 e ec48820_5413_1_409 ec48820_5413_1_535 Bool.true Bool.true (ec48820_5413_1_721 e ec_h0)

private theorem ec48820_5413_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_437 ec48820_5413_1_510) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_686 e ec_h0 (ec48820_5413_1_703 e)

private theorem ec48820_5413_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) ec48820_5413_1_555 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_538 ec48820_5413_1_555) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_538 ec48820_5413_1_555 Bool.true Bool.true (ec48820_5413_1_723 e ec_h0)

private theorem ec48820_5413_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_390 ec48820_5413_1_427) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_569 e ec48820_5413_1_390 ec48820_5413_1_427 Bool.false Bool.true (ec48820_5413_1_563 e (ec48820_5413_1_13 e) (ec48820_5413_1_168 e) ec48820_5413_1_268 ec48820_5413_1_279 (ec48820_5413_1_559 e ec48820_5413_1_36 (ec48820_5413_1_13 e) (ec48820_5413_1_230 e) (ec48820_5413_1_632 e)) (ec48820_5413_1_562 e ec48820_5413_1_57 (ec48820_5413_1_168 e) (ec48820_5413_1_315 e) (ec48820_5413_1_628 e)) (ec48820_5413_1_606 e ec_h0)) (ec48820_5413_1_717 e ec_h0)

private theorem ec48820_5413_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_508 ec48820_5413_1_493) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_696 e (ec48820_5413_1_713 e ec_h0)

private theorem ec48820_5413_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_402 ec48820_5413_1_513) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_707 e (ec48820_5413_1_712 e ec_h0)

private theorem ec48820_5413_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_412 ec48820_5413_1_503) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_706 e ec_h0 (ec48820_5413_1_725 e ec_h0)

private theorem ec48820_5413_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_524 ec48820_5413_1_530) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_680 e (ec48820_5413_1_728 e ec_h0)

private theorem ec48820_5413_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_572 e) (Nat.add ec48820_5413_1_533 ec48820_5413_1_539) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_719 e ec_h0 (ec48820_5413_1_726 e ec_h0)

private theorem ec48820_5413_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_490 ec48820_5413_1_537) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_718 e (ec48820_5413_1_727 e ec_h0)

private theorem ec48820_5413_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) ec48820_5413_1_605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_552 ec48820_5413_1_605) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_599 e ec48820_5413_1_552 ec48820_5413_1_605 Bool.true Bool.true (ec48820_5413_1_731 e ec_h0)

private theorem ec48820_5413_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec48820_5413_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48820_5413_1_491 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 737869762948382064744) ec48820_5413_1_184 (ec48820_5413_1_557 e) (Nat.add ec48820_5413_1_533 ec48820_5413_1_539) (ec48820_5413_1_497 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48820_5413_1_491 e)) (ec48820_5413_1_192 ec48820_5413_1_150) (Nat.mul (nat_lit 2) ec48820_5413_1_261) (ec48820_5413_1_570 e ec48820_5413_1_150 (ec48820_5413_1_497 e) (ec48820_5413_1_541 e) (ec48820_5413_1_574 e)) (ec48820_5413_1_579 e (ec48820_5413_1_491 e) ec48820_5413_1_261 (nat_lit 2) (ec48820_5413_1_573 e ec48820_5413_1_55 (ec48820_5413_1_491 e) (ec48820_5413_1_380 e) (ec48820_5413_1_626 e))) (nat_lit 0) ((by decide +kernel)) (ec48820_5413_1_730 e ec_h0)

private theorem ec48820_5413_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_560 e) (Nat.add ec48820_5413_1_538 ec48820_5413_1_555) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_724 e ec_h0 (ec48820_5413_1_729 e ec_h0)

private theorem ec48820_5413_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec48820_5413_1_443 e) (ec48820_5413_1_168 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 2656331146614175433140) ec48820_5413_1_197 (ec48820_5413_1_556 e) (Nat.add ec48820_5413_1_538 ec48820_5413_1_555) (ec48820_5413_1_443 e) (ec48820_5413_1_168 e) (ec48820_5413_1_211 ec48820_5413_1_114) (ec48820_5413_1_215 ec48820_5413_1_57) (ec48820_5413_1_562 e ec48820_5413_1_114 (ec48820_5413_1_443 e) (ec48820_5413_1_440 e) (ec48820_5413_1_623 e)) (ec48820_5413_1_559 e ec48820_5413_1_57 (ec48820_5413_1_168 e) (ec48820_5413_1_315 e) (ec48820_5413_1_628 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec48820_5413_1_734 e ec_h0)

private theorem ec48820_5413_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (@Max.max Real Real.instMax (ec48820_5413_1_168 e) (ec48820_5413_1_443 e)) (ec48820_5413_1_168 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec48820_5413_1_479 e).2.2.2 (ec48820_5413_1_735 e ec_h0)

private theorem ec48820_5413_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_491 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5413_1_168 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec48820_5413_1_491 e) (ec48820_5413_1_168 e) (ec48820_5413_1_736 e ec_h0)

private theorem ec48820_5413_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.add ec48820_5413_1_347 ec48820_5413_1_366) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_602 e (ec48820_5413_1_492 e) (ec48820_5413_1_195 e) ec48820_5413_1_347 ec48820_5413_1_366 (ec48820_5413_1_590 e ec48820_5413_1_155 (ec48820_5413_1_492 e) (ec48820_5413_1_551 e) (ec48820_5413_1_631 e)) (ec48820_5413_1_594 e ec48820_5413_1_220 (ec48820_5413_1_195 e) (ec48820_5413_1_586 e) (ec48820_5413_1_591 e)) (ec48820_5413_1_737 e ec_h0)

private theorem ec48820_5413_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5413_1_593 e) (Nat.mul (Nat.succ (nat_lit 99)) ec48820_5413_1_447) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5413_1_601 e ec48820_5413_1_447 Bool.false (nat_lit 99) (ec48820_5413_1_738 e ec_h0)

private theorem ec48820_5413_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e)) → @LT.lt Real Real.instLT (ec48820_5413_1_321 e) (ec48820_5413_1_497 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec48820_5413_1_497 e) (ec48820_5413_1_321 e) h

private theorem ec48820_5413_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 14757395258967641298400) ec48820_5413_1_238 (ec48820_5413_1_588 e) (Nat.add ec48820_5413_1_552 ec48820_5413_1_605) (ec48820_5413_1_732 e ec_h0 (ec48820_5413_1_599 e ec48820_5413_1_553 ec48820_5413_1_544 Bool.true Bool.true (ec48820_5413_1_666 e ec_h0 (ec48820_5413_1_702 e ec_h0 (ec48820_5413_1_601 e ec48820_5413_1_425 Bool.true (nat_lit 99) (ec48820_5413_1_682 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec48820_5413_1_321 e) (ec48820_5413_1_497 e) (ec48820_5413_1_740 e h) (ec48820_5413_1_504 e ec_h0)))))) (ec48820_5413_1_722 e ec_h0 (ec48820_5413_1_599 e ec48820_5413_1_495 ec48820_5413_1_452 Bool.true Bool.false (ec48820_5413_1_601 e ec48820_5413_1_494 Bool.true (nat_lit 99) (ec48820_5413_1_708 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec48820_5413_1_497 e) (ec48820_5413_1_491 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_321 e) (ec48820_5413_1_497 e) ((ec48820_5413_1_302 e).1 ((ec48820_5413_1_170 e).1 (ec48820_5413_1_26 e).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5413_1_13 e) (ec48820_5413_1_167 e ec_h0))) (ec48820_5413_1_740 e h)) (ec48820_5413_1_733 e ec_h0)))) (ec48820_5413_1_739 e ec_h0))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma nudge_bound_s841_oai (hw : w.Valid) {v : e.Tray} (hv : ∀ i, VecSmall (e.k * e.ℓ) (v.η i))
    {d} (hd : ∀ i, VecSmall (-100 * e.frameBound) (frac e.n (d i))) (i) :
    VecSmall e.cap ((v.nudge (w.P false) d).η i) := by
  refine ((hv i).sub ((hd i).gsmul (hw.P_bound false))).mono ?_
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec48820_5413_1_497 e) (ec48820_5413_1_321 e)) (ec48820_5413_1_741 e ec_h0)))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.nudge_bound_s841_oai
