-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1809_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:00:27.016212+00:00
-- url     : https://prove2.me/submissions/793a9a15-5fea-4926-aa62-db8b453ea5b8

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
import Definitions.hex_cc.hex_24.Def_OAIQ841OZ009
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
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
import Theorems.hex_6b.hex_7b.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_2041_1_1778_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_d0.hex_05.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_idle_size_s841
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

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

omit [Big e] in
lemma idle_pos : 0 < Fintype.card e.Idle := Fintype.card_pos

private theorem ec99905_2041_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_2041_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_14 e ec_h0).2

private theorem ec99905_2041_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_14 e ec_h0).1

private theorem ec99905_2041_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_40 e ec_h0).2

private theorem ec99905_2041_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_40 e ec_h0).1

private theorem ec99905_2041_1_76 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_2041_1_85 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_2041_1_64 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_2041_1_64 e)

private theorem ec99905_2041_1_96 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec99905_2041_1_49 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_2041_1_49

private theorem ec99905_2041_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_2041_1_93 e)

private theorem ec99905_2041_1_158 :
    ∀ (y : Real), @LE.le Real Real.instLE ec99905_2041_1_88 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec99905_2041_1_88 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_2041_1_88

private theorem ec99905_2041_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_191 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_2041_1_106 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_228 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_2041_1_167 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_2041_1_167 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_2041_1_167

private theorem ec99905_2041_1_231 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_2041_1_138 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_138 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2041_1_138 e)

private theorem ec99905_2041_1_246 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_2041_1_106), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 s ec99905_2041_1_106 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_2041_1_106

private theorem ec99905_2041_1_261 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139 → @LE.le Real Real.instLE ec99905_2041_1_139 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139

private theorem ec99905_2041_1_268 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152 → @LT.lt Real Real.instLT ec99905_2041_1_152 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152

private theorem ec99905_2041_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_93 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_2041_1_93 e) (ec99905_2041_1_13 e)

private theorem ec99905_2041_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_2041_1_64 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e)) (@Nat.cast Real Real.instNatCast ec99905_2041_1_62)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_85 e ec99905_2041_1_62

private theorem ec99905_2041_1_350 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_2041_1_352 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_139 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_2041_1_358 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_2041_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_2041_1_49) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_64 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_96 (ec99905_2041_1_64 e) (ec99905_2041_1_43 e ec_h0).2.1

private theorem ec99905_2041_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_2041_1_93 e) ec99905_2041_1_62 ((by decide +kernel))).2

private theorem ec99905_2041_1_459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_84 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_84 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_84 e) → @LE.le Real Real.instLE (ec99905_2041_1_84 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_2041_1_84 e) ec99905_2041_1_70 ((by decide +kernel))).2

private theorem ec99905_2041_1_460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (ec99905_2041_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_2041_1_43 e ec_h0).1

private theorem ec99905_2041_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) y) b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_138 e) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_2041_1_154 e) y)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) a b) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_2041_1_138 e) (ec99905_2041_1_154 e)

private theorem ec99905_2041_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) ec99905_2041_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_458 e).2.1

private theorem ec99905_2041_1_518 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2041_1_504)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_2041_1_504)) ec99905_2041_1_504) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_2041_1_504

private theorem ec99905_2041_1_520 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_2041_1_504) :=
  ec99905_2041_1_518.1

private theorem ec99905_2041_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_517 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_517 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2041_1_517 e)

private theorem ec99905_2041_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_516 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_516 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_2041_1_516 e)

private theorem ec99905_2041_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_521 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_2041_1_521 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_2041_1_521 e)

private theorem ec99905_2041_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_548 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2041_1_548 e)

private theorem ec99905_2041_1_554 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_2041_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec99905_2041_1_88)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_2041_1_155 ec99905_2041_1_88 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_2041_1_62)

private theorem ec99905_2041_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_2041_1_545 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_2041_1_545 e))) (ec99905_2041_1_545 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_2041_1_545 e)

private theorem ec99905_2041_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_534 e) (ec99905_2041_1_534 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2041_1_534 e)

private theorem ec99905_2041_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_540 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_2041_1_540 e)

private theorem ec99905_2041_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_2041_1_545 e))) (ec99905_2041_1_545 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_562 e).2

private theorem ec99905_2041_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_2041_1_545 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_562 e).1

private theorem ec99905_2041_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_467 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_2041_1_467 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_467 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_157 e (ec99905_2041_1_467 e)

private theorem ec99905_2041_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_93 e) → @LE.le Real Real.instLE (ec99905_2041_1_93 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_157 e (ec99905_2041_1_471 e)).2

private theorem ec99905_2041_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_471 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_471 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_588 e).2.1

private theorem ec99905_2041_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_93 e) (ec99905_2041_1_467 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_2041_1_467 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_586 e).2.2.1

private theorem ec99905_2041_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)

private theorem ec99905_2041_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_547 e) → @LE.le Real Real.instLE (ec99905_2041_1_547 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_2041_1_13 e) → @LE.le Real Real.instLE (ec99905_2041_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_2041_1_608 e).2.2.2.2

private theorem ec99905_2041_1_662 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_152 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_2041_1_152 ec99905_2041_1_88 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_2041_1_49))

private theorem ec99905_2041_1_761 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_763 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_73 ec99905_2041_1_703 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_764 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703

private theorem ec99905_2041_1_768 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_2041_1_765

private theorem ec99905_2041_1_771 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_2041_1_765

private theorem ec99905_2041_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) ec99905_2041_1_106 (ec99905_2041_1_738 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_246 (ec99905_2041_1_738 e)

private theorem ec99905_2041_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_219 (ec99905_2041_1_738 e)

private theorem ec99905_2041_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_231 (ec99905_2041_1_738 e)

private theorem ec99905_2041_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_216 (ec99905_2041_1_738 e)

private theorem ec99905_2041_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_794 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_794 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_794 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_794 e)

private theorem ec99905_2041_1_840 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

private theorem ec99905_2041_1_842 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_232 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

private theorem ec99905_2041_1_844 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109096) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109096) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109096) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

private theorem ec99905_2041_1_846 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 ec99905_2041_1_232 ec99905_2041_1_762 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762

private theorem ec99905_2041_1_847 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_2041_1_836

private theorem ec99905_2041_1_848 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_2041_1_836

private theorem ec99905_2041_1_850 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_2041_1_836

private theorem ec99905_2041_1_852 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_2041_1_836

private theorem ec99905_2041_1_853 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_2041_1_836

private theorem ec99905_2041_1_856 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

private theorem ec99905_2041_1_858 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 ec99905_2041_1_129 ec99905_2041_1_793 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

private theorem ec99905_2041_1_860 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

private theorem ec99905_2041_1_861 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

private theorem ec99905_2041_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_115 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

private theorem ec99905_2041_1_864 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 ec99905_2041_1_115 ec99905_2041_1_791 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791

private theorem ec99905_2041_1_865 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

private theorem ec99905_2041_1_868 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 50700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 50700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 50700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_129 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793

private theorem ec99905_2041_1_869 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_857 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_857 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_2041_1_857

private theorem ec99905_2041_1_870 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_2041_1_857

private theorem ec99905_2041_1_871 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_857 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_857 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_2041_1_857

private theorem ec99905_2041_1_872 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_859 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_859 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_2041_1_859

private theorem ec99905_2041_1_874 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_859 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_859 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_2041_1_859

private theorem ec99905_2041_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_552 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_93 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_2041_1_552 e) (ec99905_2041_1_93 e) (ec99905_2041_1_44 e ec_h0) (ec99905_2041_1_567 e)

private theorem ec99905_2041_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_93 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_552 e) (ec99905_2041_1_93 e) (ec99905_2041_1_567 e) (ec99905_2041_1_44 e ec_h0)

private theorem ec99905_2041_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_105 (ec99905_2041_1_851 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e)

private theorem ec99905_2041_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_905 e)

private theorem ec99905_2041_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_2041_1_84 e) ec99905_2041_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_459 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_514 (ec99905_2041_1_84 e) ec99905_2041_1_520 (ec99905_2041_1_41 e ec_h0))

private theorem ec99905_2041_1_927 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 ec99905_2041_1_88 ec99905_2041_1_345 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_2041_1_836 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_345) :=
  ec99905_2041_1_853 ec99905_2041_1_88 ec99905_2041_1_345

private theorem ec99905_2041_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_194 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

private theorem ec99905_2041_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_194 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

private theorem ec99905_2041_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) ec99905_2041_1_194 (ec99905_2041_1_919 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

private theorem ec99905_2041_1_950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)

private theorem ec99905_2041_1_951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_948 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_948 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_948 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_948 e)

private theorem ec99905_2041_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_948 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_948 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_948 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_948 e)

private theorem ec99905_2041_1_1021 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) ec99905_2041_1_48 (ec99905_2041_1_981 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)

private theorem ec99905_2041_1_1024 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)

private theorem ec99905_2041_1_1025 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18889465931478601255774876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18889465931478601255774876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18889465931478601255774876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_48 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e)

private theorem ec99905_2041_1_1028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1026 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1026 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1026 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1026 e)

private theorem ec99905_2041_1_1042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_223 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_223 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1045 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_223 (ec99905_2041_1_996 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)

private theorem ec99905_2041_1_1051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1043 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1043 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1043 e)

private theorem ec99905_2041_1_1108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_608 e).1 ((ec99905_2041_1_458 e).1 (ec99905_2041_1_883 e ec_h0)) (ec99905_2041_1_460 e ec_h0)

private theorem ec99905_2041_1_1109 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_38 ec99905_2041_1_271 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763

private theorem ec99905_2041_1_1122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) ec99905_2041_1_106 (ec99905_2041_1_1103 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_246 (ec99905_2041_1_1103 e)

private theorem ec99905_2041_1_1123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_216 (ec99905_2041_1_1103 e)

private theorem ec99905_2041_1_1125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_219 (ec99905_2041_1_1103 e)

private theorem ec99905_2041_1_1127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_106 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_231 (ec99905_2041_1_1103 e)

private theorem ec99905_2041_1_1128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_2041_1_507 (ec99905_2041_1_1077 e)) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_2041_1_507 (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 10))

private theorem ec99905_2041_1_1132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) ec99905_2041_1_50 ec99905_2041_1_561 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_790 e ec99905_2041_1_50 (ec99905_2041_1_154 e) ec99905_2041_1_561 (ec99905_2041_1_787 e)

private theorem ec99905_2041_1_1134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_684 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_2041_1_684 e) (ec99905_2041_1_13 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.ell_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) ((ec99905_2041_1_588 e).1 (ec99905_2041_1_883 e ec_h0))

private theorem ec99905_2041_1_1155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 ec99905_2041_1_117 ec99905_2041_1_625 :=
  ec99905_2041_1_844 ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625 ec99905_2041_1_846

private theorem ec99905_2041_1_1156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_2041_1_547 e) (ec99905_2041_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_13 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_2041_1_621 e).2.2.2.2.2.2.1 (ec99905_2041_1_1108 e ec_h0)

private theorem ec99905_2041_1_1159 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 ec99905_2041_1_74 ec99905_2041_1_720 :=
  ec99905_2041_1_861 ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720 ec99905_2041_1_864

private theorem ec99905_2041_1_1160 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 ec99905_2041_1_51 ec99905_2041_1_707 :=
  ec99905_2041_1_860 ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707 ec99905_2041_1_858

private theorem ec99905_2041_1_1161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_521 e) (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2041_1_521 e) (ec99905_2041_1_138 e) (ec99905_2041_1_521 e) (ec99905_2041_1_233 e ec99905_2041_1_88 (ec99905_2041_1_521 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_2041_1_88) (ec99905_2041_1_531 e)) (ec99905_2041_1_242 e)

private theorem ec99905_2041_1_1166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_898 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_268 (ec99905_2041_1_898 e) ec99905_2041_1_662 (ec99905_2041_1_96 (ec99905_2041_1_881 e) (OAI.NumberTheory.Transcendence.Mobile.Layout.idle_pos e)).1

private theorem ec99905_2041_1_1176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_47 (ec99905_2041_1_747 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_909 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e)

private theorem ec99905_2041_1_1182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_128 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_128 (ec99905_2041_1_1180 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419143078088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419143078088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419143078088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_128 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e)

private theorem ec99905_2041_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1181 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1181 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1181 e)

private theorem ec99905_2041_1_1189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_738 e) ec99905_2041_1_18 ec99905_2041_1_321 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_790 e ec99905_2041_1_18 ec99905_2041_1_152 ec99905_2041_1_321 (ec99905_2041_1_1132 e)

private theorem ec99905_2041_1_1197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) ec99905_2041_1_120 (ec99905_2041_1_816 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_950 e ec99905_2041_1_120 (ec99905_2041_1_154 e) (ec99905_2041_1_816 e) (ec99905_2041_1_947 e)

private theorem ec99905_2041_1_1207 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 ec99905_2041_1_56 ec99905_2041_1_513 :=
  ec99905_2041_1_844 ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513 ec99905_2041_1_1155

private theorem ec99905_2041_1_1208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

private theorem ec99905_2041_1_1209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_213 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

private theorem ec99905_2041_1_1211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 188894659314786012559131160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 188894659314786012559131160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 188894659314786012559131160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_213 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

private theorem ec99905_2041_1_1213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) ec99905_2041_1_213 (ec99905_2041_1_1199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)

private theorem ec99905_2041_1_1214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1212 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1212 e)

private theorem ec99905_2041_1_1222 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 ec99905_2041_1_24 ec99905_2041_1_281 :=
  ec99905_2041_1_860 ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281 ec99905_2041_1_1160

private theorem ec99905_2041_1_1223 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 ec99905_2041_1_33 ec99905_2041_1_286 :=
  ec99905_2041_1_861 ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286 ec99905_2041_1_1159

private theorem ec99905_2041_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_53 (ec99905_2041_1_1219 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e)

private theorem ec99905_2041_1_1230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) ec99905_2041_1_88 ec99905_2041_1_344 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_344) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1218 e ec99905_2041_1_88 ec99905_2041_1_344

private theorem ec99905_2041_1_1232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) ec99905_2041_1_12 ec99905_2041_1_325 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) ec99905_2041_1_12 (ec99905_2041_1_917 e) ec99905_2041_1_325 (ec99905_2041_1_1021 e)

private theorem ec99905_2041_1_1233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e ec99905_2041_1_159 ec99905_2041_1_88 (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) (ec99905_2041_1_564 e) (ec99905_2041_1_1161 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_2041_1_159 ec99905_2041_1_88 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_2041_1_77))

private theorem ec99905_2041_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_107 ec99905_2041_1_824 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)

private theorem ec99905_2041_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) ec99905_2041_1_26 ec99905_2041_1_317 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_909 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)

private theorem ec99905_2041_1_1244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_225 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

private theorem ec99905_2041_1_1245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_225 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

private theorem ec99905_2041_1_1246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657393006280161280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657393006280161280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657393006280161280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

private theorem ec99905_2041_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) ec99905_2041_1_225 (ec99905_2041_1_1239 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)

private theorem ec99905_2041_1_1249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1247 e)

private theorem ec99905_2041_1_1254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e ec99905_2041_1_155 ec99905_2041_1_166 (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) (ec99905_2041_1_550 e) (ec99905_2041_1_182 e (nat_lit 10) ec99905_2041_1_88 (ec99905_2041_1_138 e) (ec99905_2041_1_1161 e)) ec99905_2041_1_554

private theorem ec99905_2041_1_1255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) (ec99905_2041_1_920 e ec_h0) (ec99905_2041_1_933 e)) (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) ec99905_2041_1_88 ec99905_2041_1_274 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_88) (Nat.mul n ec99905_2041_1_274) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1252 e ec99905_2041_1_88 ec99905_2041_1_274

private theorem ec99905_2041_1_1260 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 ec99905_2041_1_30 ec99905_2041_1_340 :=
  ec99905_2041_1_844 ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340 ec99905_2041_1_1207

private theorem ec99905_2041_1_1268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) ec99905_2041_1_68 ec99905_2041_1_565 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_950 e ec99905_2041_1_68 (ec99905_2041_1_517 e) ec99905_2041_1_565 (ec99905_2041_1_1197 e)

private theorem ec99905_2041_1_1271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) ec99905_2041_1_50 (ec99905_2041_1_1034 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1125 e ec99905_2041_1_50 (ec99905_2041_1_456 e) (ec99905_2041_1_1034 e) (ec99905_2041_1_1122 e)

private theorem ec99905_2041_1_1272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_2041_1_1129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) (ec99905_2041_1_1077 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_2041_1_1129 e) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 0) (ec99905_2041_1_1128 e)

private theorem ec99905_2041_1_1273 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_232 (nat_lit 1)) :=
  ec99905_2041_1_840 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec99905_2041_1_1260

private theorem ec99905_2041_1_1278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_60 ec99905_2041_1_555 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e)

private theorem ec99905_2041_1_1283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) ec99905_2041_1_7 ec99905_2041_1_284 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_950 e ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284 (ec99905_2041_1_1268 e)

private theorem ec99905_2041_1_1298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_194 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_946 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec99905_2041_1_1283 e)

private theorem ec99905_2041_1_1299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) ec99905_2041_1_39 ec99905_2041_1_330 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1045 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)

private theorem ec99905_2041_1_1304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_2041_1_106 (ec99905_2041_1_1103 e) ec99905_2041_1_18 (ec99905_2041_1_922 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1125 e ec99905_2041_1_18 (ec99905_2041_1_506 e) (ec99905_2041_1_922 e) (ec99905_2041_1_1271 e)

private theorem ec99905_2041_1_1305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_58 (ec99905_2041_1_1150 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1184 e ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e) (ec99905_2041_1_1183 e)

private theorem ec99905_2041_1_1309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_433 e (ec99905_2041_1_517 e)) (ec99905_2041_1_692 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2041_1_433 e (ec99905_2041_1_517 e)) (ec99905_2041_1_692 e) (ec99905_2041_1_788 e) (ec99905_2041_1_233 e (ec99905_2041_1_517 e) (ec99905_2041_1_521 e) (ec99905_2041_1_655 e) (ec99905_2041_1_788 e) (ec99905_2041_1_242 e) (ec99905_2041_1_523 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_2041_1_517 e) (ec99905_2041_1_521 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_531 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2041_1_517 e) (ec99905_2041_1_138 e) (ec99905_2041_1_655 e) (ec99905_2041_1_521 e) (ec99905_2041_1_788 e) (ec99905_2041_1_523 e) (ec99905_2041_1_242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_2041_1_517 e) ec99905_2041_1_88 (ec99905_2041_1_521 e) (ec99905_2041_1_521 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_2041_1_521 e))))

private theorem ec99905_2041_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_223 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1044 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_2041_1_1299 e)

private theorem ec99905_2041_1_1313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

private theorem ec99905_2041_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

private theorem ec99905_2041_1_1315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28039050992038518462160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28039050992038518462160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28039050992038518462160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

private theorem ec99905_2041_1_1316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_626 (ec99905_2041_1_1308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)

private theorem ec99905_2041_1_1317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_2041_1_1312 e)

private theorem ec99905_2041_1_1328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_263 e)) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) y l → @Eq Real y (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_263 e)

private theorem ec99905_2041_1_1333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) ec99905_2041_1_101 (ec99905_2041_1_1152 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1208 e ec99905_2041_1_101 (ec99905_2041_1_917 e) (ec99905_2041_1_1152 e) (ec99905_2041_1_1213 e)

private theorem ec99905_2041_1_1338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_35 (ec99905_2041_1_1093 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)

private theorem ec99905_2041_1_1341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_636 (ec99905_2041_1_1337 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

private theorem ec99905_2041_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

private theorem ec99905_2041_1_1344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

private theorem ec99905_2041_1_1345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17000519338330722773639600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17000519338330722773639600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17000519338330722773639600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)

private theorem ec99905_2041_1_1346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1342 e)

private theorem ec99905_2041_1_1357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) ec99905_2041_1_530 ec99905_2041_1_706 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_2041_1_530) (Nat.mul n ec99905_2041_1_706) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1347 e ec99905_2041_1_530 ec99905_2041_1_706

private theorem ec99905_2041_1_1358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) ec99905_2041_1_123 (ec99905_2041_1_1235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1246 e ec99905_2041_1_123 ec99905_2041_1_42 (ec99905_2041_1_1235 e) (ec99905_2041_1_1248 e)

private theorem ec99905_2041_1_1361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e (ec99905_2041_1_517 e) (ec99905_2041_1_463 e) (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) (ec99905_2041_1_1309 e) (ec99905_2041_1_490 e ec99905_2041_1_155 (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) (ec99905_2041_1_563 e) (ec99905_2041_1_550 e)) (ec99905_2041_1_339 e)

private theorem ec99905_2041_1_1362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_634 (ec99905_2041_1_1359 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

private theorem ec99905_2041_1_1364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

private theorem ec99905_2041_1_1365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

private theorem ec99905_2041_1_1366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116056878683004400840999208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116056878683004400840999208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116056878683004400840999208) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)

private theorem ec99905_2041_1_1367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1363 e)

private theorem ec99905_2041_1_1376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_198 e (ec99905_2041_1_516 e) (ec99905_2041_1_211 e ec99905_2041_1_159) (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_2041_1_433 e (ec99905_2041_1_516 e)) (ec99905_2041_1_691 e) (ec99905_2041_1_789 e) (ec99905_2041_1_233 e (ec99905_2041_1_516 e) (ec99905_2041_1_521 e) (ec99905_2041_1_666 e) (ec99905_2041_1_789 e) (ec99905_2041_1_242 e) (ec99905_2041_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_2041_1_138 e) ec99905_2041_1_88 (ec99905_2041_1_666 e) (ec99905_2041_1_666 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_2041_1_666 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_2041_1_516 e) (ec99905_2041_1_138 e) (ec99905_2041_1_666 e) (ec99905_2041_1_521 e) (ec99905_2041_1_789 e) (ec99905_2041_1_526 e) (ec99905_2041_1_242 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_2041_1_138 e) (ec99905_2041_1_666 e) ec99905_2041_1_88 (ec99905_2041_1_666 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_2041_1_666 e))))) (ec99905_2041_1_490 e ec99905_2041_1_159 (ec99905_2041_1_534 e) (ec99905_2041_1_540 e) (ec99905_2041_1_563 e) (ec99905_2041_1_564 e)) (ec99905_2041_1_85 e ec99905_2041_1_77)

private theorem ec99905_2041_1_1377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_676 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1370 e (ec99905_2041_1_676 e)

private theorem ec99905_2041_1_1378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) ec99905_2041_1_15 ec99905_2041_1_292 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1184 e ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292 (ec99905_2041_1_1305 e)

private theorem ec99905_2041_1_1380 :
    @LT.lt Real Real.instLT ec99905_2041_1_535 ec99905_2041_1_149 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_2041_1_73 ec99905_2041_1_703 (Nat.add ec99905_2041_1_348 ec99905_2041_1_244) ec99905_2041_1_535 ec99905_2041_1_149 (Nat.mul (nat_lit 10) ec99905_2041_1_201) (Nat.mul (nat_lit 7) ec99905_2041_1_121) (ec99905_2041_1_771 ec99905_2041_1_530 ec99905_2041_1_201 (nat_lit 10) (ec99905_2041_1_761 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763)) (ec99905_2041_1_768 ec99905_2041_1_88 ec99905_2041_1_121 (nat_lit 7) (ec99905_2041_1_764 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_2041_1_1109)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_2041_1_765 ec99905_2041_1_538 ec99905_2041_1_170 ec99905_2041_1_348 ec99905_2041_1_244 (ec99905_2041_1_768 ec99905_2041_1_530 ec99905_2041_1_208 (nat_lit 100) (ec99905_2041_1_764 ec99905_2041_1_38 ec99905_2041_1_530 ec99905_2041_1_271 ec99905_2041_1_763)) (ec99905_2041_1_771 ec99905_2041_1_88 ec99905_2041_1_114 (nat_lit 70) (ec99905_2041_1_761 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_2041_1_1109)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec99905_2041_1_1381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) ec99905_2041_1_52 ec99905_2041_1_704 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1208 e ec99905_2041_1_52 (ec99905_2041_1_1079 e) ec99905_2041_1_704 (ec99905_2041_1_1333 e)

private theorem ec99905_2041_1_1382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) ec99905_2041_1_21 ec99905_2041_1_306 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1208 e ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306 (ec99905_2041_1_1381 e)

private theorem ec99905_2041_1_1383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) ec99905_2041_1_75 (ec99905_2041_1_1151 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1246 e ec99905_2041_1_75 (ec99905_2041_1_1079 e) (ec99905_2041_1_1151 e) (ec99905_2041_1_1358 e)

private theorem ec99905_2041_1_1384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_213 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1209 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188894659314786012559131160)) (ec99905_2041_1_1382 e)

private theorem ec99905_2041_1_1385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) ec99905_2041_1_10 ec99905_2041_1_336 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1246 e ec99905_2041_1_10 (ec99905_2041_1_1133 e) ec99905_2041_1_336 (ec99905_2041_1_1383 e)

private theorem ec99905_2041_1_1386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_616 (ec99905_2041_1_1303 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_616 (ec99905_2041_1_63 e) (ec99905_2041_1_1303 e) (ec99905_2041_1_1316 e)

private theorem ec99905_2041_1_1387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_225 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1245 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657393006280161280)) (ec99905_2041_1_1385 e)

private theorem ec99905_2041_1_1388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_613 (ec99905_2041_1_1334 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_613 ec99905_2041_1_46 (ec99905_2041_1_1334 e) (ec99905_2041_1_1341 e)

private theorem ec99905_2041_1_1389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_619) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_619 (ec99905_2041_1_1077 e) (ec99905_2041_1_1335 e) (ec99905_2041_1_1362 e)

private theorem ec99905_2041_1_1390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_619 (ec99905_2041_1_1335 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_619 (ec99905_2041_1_1077 e) (ec99905_2041_1_1335 e) (ec99905_2041_1_1362 e)

private theorem ec99905_2041_1_1391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_2041_1_169 (ec99905_2041_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_2041_1_105 (ec99905_2041_1_851 e) (Nat.add ec99905_2041_1_604 ec99905_2041_1_596) ec99905_2041_1_169 (ec99905_2041_1_583 e) (Nat.mul (nat_lit 100000) ec99905_2041_1_207) (ec99905_2041_1_147 ec99905_2041_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_905 e) ec99905_2041_1_88 ec99905_2041_1_207 (nat_lit 100000) (ec99905_2041_1_912 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_2041_1_1243 e))) (ec99905_2041_1_908 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_905 e) ec99905_2041_1_604 ec99905_2041_1_596 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_905 e) ec99905_2041_1_573 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_905 e) ec99905_2041_1_167 (ec99905_2041_1_165 e) ec99905_2041_1_323 ec99905_2041_1_394 (ec99905_2041_1_915 e ec99905_2041_1_88 ec99905_2041_1_240 (nat_lit 100) (ec99905_2041_1_908 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_2041_1_1243 e))) (ec99905_2041_1_912 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e)) (ec99905_2041_1_228 ec99905_2041_1_532 (ec99905_2041_1_165 e) (ec99905_2041_1_228 ec99905_2041_1_504 ec99905_2041_1_532 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_504 ec99905_2041_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_2041_1_504 ec99905_2041_1_88 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_532 ec99905_2041_1_504 ec99905_2041_1_518.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_2041_1_514 (ec99905_2041_1_84 e) (ec99905_2041_1_41 e ec_h0) ec99905_2041_1_520)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_905 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_2041_1_165 e)) (ec99905_2041_1_583 e) ec99905_2041_1_447 ec99905_2041_1_347 (ec99905_2041_1_915 e (ec99905_2041_1_165 e) ec99905_2041_1_378 (nat_lit 1000) (ec99905_2041_1_908 e ec99905_2041_1_47 (ec99905_2041_1_165 e) (ec99905_2041_1_747 e) (ec99905_2041_1_913 e))) (ec99905_2041_1_912 e ec99905_2041_1_26 (ec99905_2041_1_583 e) ec99905_2041_1_317 (ec99905_2041_1_1176 e)) (ec99905_2041_1_459 e).2.1))

private theorem ec99905_2041_1_1392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_603 (ec99905_2041_1_1297 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_603 (ec99905_2041_1_576 e) (ec99905_2041_1_1297 e) (ec99905_2041_1_1386 e)

private theorem ec99905_2041_1_1393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_602 (ec99905_2041_1_1331 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_602 ec99905_2041_1_45 (ec99905_2041_1_1331 e) (ec99905_2041_1_1388 e)

private theorem ec99905_2041_1_1394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_598 (ec99905_2041_1_1329 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_598 (ec99905_2041_1_692 e) (ec99905_2041_1_1329 e) (ec99905_2041_1_1390 e)

private theorem ec99905_2041_1_1395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_580 (ec99905_2041_1_1287 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_580 (ec99905_2041_1_690 e) (ec99905_2041_1_1287 e) (ec99905_2041_1_1392 e)

private theorem ec99905_2041_1_1396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_575 (ec99905_2041_1_1310 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_575 (ec99905_2041_1_63 e) (ec99905_2041_1_1310 e) (ec99905_2041_1_1393 e)

private theorem ec99905_2041_1_1397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_542 (ec99905_2041_1_1276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_542 (ec99905_2041_1_692 e) (ec99905_2041_1_1276 e) (ec99905_2041_1_1395 e)

private theorem ec99905_2041_1_1398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_570 (ec99905_2041_1_1307 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_570 (ec99905_2041_1_545 e) (ec99905_2041_1_1307 e) (ec99905_2041_1_1394 e)

private theorem ec99905_2041_1_1399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_525 (ec99905_2041_1_1266 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_525 (ec99905_2041_1_705 e) (ec99905_2041_1_1266 e) (ec99905_2041_1_1397 e)

private theorem ec99905_2041_1_1400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_543 (ec99905_2041_1_1306 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_543 ec99905_2041_1_42 (ec99905_2041_1_1306 e) (ec99905_2041_1_1396 e)

private theorem ec99905_2041_1_1401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_549 (ec99905_2041_1_1301 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_549 (ec99905_2041_1_589 e) (ec99905_2041_1_1301 e) (ec99905_2041_1_1398 e)

private theorem ec99905_2041_1_1402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_499 (ec99905_2041_1_1258 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_499 (ec99905_2041_1_545 e) (ec99905_2041_1_1258 e) (ec99905_2041_1_1399 e)

private theorem ec99905_2041_1_1403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_529 (ec99905_2041_1_1302 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_529 (ec99905_2041_1_576 e) (ec99905_2041_1_1302 e) (ec99905_2041_1_1400 e)

private theorem ec99905_2041_1_1404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_464 (ec99905_2041_1_1231 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_464 (ec99905_2041_1_589 e) (ec99905_2041_1_1231 e) (ec99905_2041_1_1402 e)

private theorem ec99905_2041_1_1405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_527 (ec99905_2041_1_1295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_527 (ec99905_2041_1_540 e) (ec99905_2041_1_1295 e) (ec99905_2041_1_1401 e)

private theorem ec99905_2041_1_1406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_436 (ec99905_2041_1_1194 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_436 (ec99905_2041_1_540 e) (ec99905_2041_1_1194 e) (ec99905_2041_1_1404 e)

private theorem ec99905_2041_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_511 (ec99905_2041_1_1294 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_511 (ec99905_2041_1_690 e) (ec99905_2041_1_1294 e) (ec99905_2041_1_1403 e)

private theorem ec99905_2041_1_1408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_138 e) ec99905_2041_1_685 → @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_778 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1326 e (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) ec99905_2041_1_778 ec99905_2041_1_685 (ec99905_2041_1_1313 e ec99905_2041_1_436 (ec99905_2041_1_540 e) (ec99905_2041_1_1194 e) (ec99905_2041_1_1404 e))

private theorem ec99905_2041_1_1409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1099) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1099 Bool.false (nat_lit 19) (ec99905_2041_1_1320 e (ec99905_2041_1_705 e) (ec99905_2041_1_63 e) ec99905_2041_1_829 ec99905_2041_1_884 (ec99905_2041_1_1313 e ec99905_2041_1_525 (ec99905_2041_1_705 e) (ec99905_2041_1_1266 e) (ec99905_2041_1_1397 e)) (ec99905_2041_1_1314 e ec99905_2041_1_616 (ec99905_2041_1_63 e) (ec99905_2041_1_1303 e) (ec99905_2041_1_1316 e)) (ec99905_2041_1_1134 e ec_h0))

private theorem ec99905_2041_1_1410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_548 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_363 (ec99905_2041_1_548 e) (ec99905_2041_1_1170 e) (ec99905_2041_1_1406 e)

private theorem ec99905_2041_1_1411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_548 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_363 (ec99905_2041_1_548 e) (ec99905_2041_1_1170 e) (ec99905_2041_1_1406 e)

private theorem ec99905_2041_1_1412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_363 (ec99905_2041_1_1170 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_363 (ec99905_2041_1_548 e) (ec99905_2041_1_1170 e) (ec99905_2041_1_1406 e)

private theorem ec99905_2041_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_548 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_509) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_509 (ec99905_2041_1_548 e) (ec99905_2041_1_1289 e) (ec99905_2041_1_1405 e)

private theorem ec99905_2041_1_1414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_509 (ec99905_2041_1_1289 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_509 (ec99905_2041_1_548 e) (ec99905_2041_1_1289 e) (ec99905_2041_1_1405 e)

private theorem ec99905_2041_1_1415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_548 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_509) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_509 (ec99905_2041_1_548 e) (ec99905_2041_1_1289 e) (ec99905_2041_1_1405 e)

private theorem ec99905_2041_1_1416 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_2041_1_836 (Nat.add ec99905_2041_1_671 ec99905_2041_1_1012) (Bool.or Bool.true Bool.true) :=
  ec99905_2041_1_847 ec99905_2041_1_671 ec99905_2041_1_1012 Bool.true Bool.true (ec99905_2041_1_852 ec99905_2041_1_632 Bool.true (nat_lit 511) (ec99905_2041_1_848 ec99905_2041_1_86 ec99905_2041_1_149 ec99905_2041_1_481 ec99905_2041_1_379 (ec99905_2041_1_850 ec99905_2041_1_45 ec99905_2041_1_437 (nat_lit 10) (ec99905_2041_1_842 ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513 ec99905_2041_1_1155)) (ec99905_2041_1_927 (nat_lit 7) ec99905_2041_1_1273) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 108) ec99905_2041_1_115 ec99905_2041_1_791 (Nat.add ec99905_2041_1_582 ec99905_2041_1_611) ec99905_2041_1_86 ec99905_2041_1_149 (Nat.mul (nat_lit 10) ec99905_2041_1_364) (Nat.mul (nat_lit 7) ec99905_2041_1_206) (ec99905_2041_1_874 ec99905_2041_1_45 ec99905_2041_1_364 (nat_lit 10) (ec99905_2041_1_856 ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720 ec99905_2041_1_864)) (ec99905_2041_1_872 ec99905_2041_1_88 ec99905_2041_1_206 (nat_lit 7) (ec99905_2041_1_863 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99905_2041_1_1223)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_2041_1_859 ec99905_2041_1_582 ec99905_2041_1_611 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_2041_1_859 ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_415 ec99905_2041_1_303 (ec99905_2041_1_872 ec99905_2041_1_530 ec99905_2041_1_276 (nat_lit 10) (ec99905_2041_1_863 ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286 ec99905_2041_1_1159)) (ec99905_2041_1_874 ec99905_2041_1_88 ec99905_2041_1_239 (nat_lit 7) (ec99905_2041_1_856 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec99905_2041_1_1223)) ec99905_2041_1_1380) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_2041_1_859 ec99905_2041_1_579 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 ec99905_2041_1_859 ec99905_2041_1_45 ec99905_2041_1_530 ec99905_2041_1_409 ec99905_2041_1_343 (ec99905_2041_1_863 ec99905_2041_1_74 ec99905_2041_1_45 ec99905_2041_1_720 ec99905_2041_1_864) (ec99905_2041_1_856 ec99905_2041_1_33 ec99905_2041_1_530 ec99905_2041_1_286 ec99905_2041_1_1159) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec99905_2041_1_847 ec99905_2041_1_698 ec99905_2041_1_821 Bool.true Bool.false (ec99905_2041_1_852 ec99905_2041_1_660 Bool.true (nat_lit 9) (ec99905_2041_1_848 ec99905_2041_1_82 ec99905_2041_1_135 ec99905_2041_1_503 ec99905_2041_1_396 (ec99905_2041_1_850 ec99905_2041_1_46 ec99905_2041_1_466 (nat_lit 512) (ec99905_2041_1_842 ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625 ec99905_2041_1_846)) (ec99905_2041_1_927 (nat_lit 833) ec99905_2041_1_1273) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 50700) ec99905_2041_1_129 ec99905_2041_1_793 (Nat.add ec99905_2041_1_610 ec99905_2041_1_641) ec99905_2041_1_82 ec99905_2041_1_135 (Nat.mul (nat_lit 512) ec99905_2041_1_376) (Nat.mul (nat_lit 833) ec99905_2041_1_212) (ec99905_2041_1_871 ec99905_2041_1_46 ec99905_2041_1_376 (nat_lit 512) (ec99905_2041_1_865 ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707 ec99905_2041_1_858)) (ec99905_2041_1_870 ec99905_2041_1_88 ec99905_2041_1_212 (nat_lit 833) (ec99905_2041_1_868 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec99905_2041_1_1222)) (nat_lit 4) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_2041_1_857 ec99905_2041_1_610 ec99905_2041_1_641 Bool.true Bool.false (ec99905_2041_1_869 ec99905_2041_1_568 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_2041_1_857 ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_366 ec99905_2041_1_272 (ec99905_2041_1_870 ec99905_2041_1_530 ec99905_2041_1_334 (nat_lit 10) (ec99905_2041_1_868 ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281 ec99905_2041_1_1160)) (ec99905_2041_1_871 ec99905_2041_1_88 ec99905_2041_1_218 (nat_lit 7) (ec99905_2041_1_865 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec99905_2041_1_1222)) ec99905_2041_1_1380)) (ec99905_2041_1_869 ec99905_2041_1_618 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec99905_2041_1_857 ec99905_2041_1_92 ec99905_2041_1_546 ec99905_2041_1_429 ec99905_2041_1_413 (ec99905_2041_1_870 ec99905_2041_1_46 ec99905_2041_1_367 (nat_lit 256) (ec99905_2041_1_868 ec99905_2041_1_51 ec99905_2041_1_46 ec99905_2041_1_707 ec99905_2041_1_858)) (ec99905_2041_1_871 ec99905_2041_1_530 ec99905_2041_1_342 (nat_lit 595) (ec99905_2041_1_865 ec99905_2041_1_24 ec99905_2041_1_530 ec99905_2041_1_281 ec99905_2041_1_1160)) ec99905_2041_1_358)))))) (ec99905_2041_1_852 ec99905_2041_1_803 Bool.false (nat_lit 5119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 ec99905_2041_1_836 ec99905_2041_1_42 ec99905_2041_1_287 ec99905_2041_1_380 ec99905_2041_1_678 (ec99905_2041_1_842 ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340 ec99905_2041_1_1207) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 ec99905_2041_1_836 ec99905_2041_1_95 ec99905_2041_1_46 ec99905_2041_1_476 ec99905_2041_1_473 (ec99905_2041_1_853 ec99905_2041_1_45 ec99905_2041_1_431 (nat_lit 1) (ec99905_2041_1_840 ec99905_2041_1_56 ec99905_2041_1_45 ec99905_2041_1_513 ec99905_2041_1_1155)) (ec99905_2041_1_840 ec99905_2041_1_117 ec99905_2041_1_46 ec99905_2041_1_625 ec99905_2041_1_846)) ec99905_2041_1_350)))

private theorem ec99905_2041_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_1133 e) ec99905_2041_1_770 → @LT.lt Real Real.instLT (ec99905_2041_1_690 e) (ec99905_2041_1_1133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_817 ec99905_2041_1_770) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1351 e (ec99905_2041_1_690 e) (ec99905_2041_1_1133 e) ec99905_2041_1_817 ec99905_2041_1_770 (ec99905_2041_1_1343 e ec99905_2041_1_511 (ec99905_2041_1_690 e) (ec99905_2041_1_1294 e) (ec99905_2041_1_1403 e))

private theorem ec99905_2041_1_1418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_461 (ec99905_2041_1_1279 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_461 (ec99905_2041_1_917 e) (ec99905_2041_1_1279 e) (ec99905_2041_1_1407 e)

private theorem ec99905_2041_1_1419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_917 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_461) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_461 (ec99905_2041_1_917 e) (ec99905_2041_1_1279 e) (ec99905_2041_1_1407 e)

private theorem ec99905_2041_1_1420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_917 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_461) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_461 (ec99905_2041_1_917 e) (ec99905_2041_1_1279 e) (ec99905_2041_1_1407 e)

private theorem ec99905_2041_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_534 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_300 (ec99905_2041_1_534 e) (ec99905_2041_1_1144 e) (ec99905_2041_1_1412 e)

private theorem ec99905_2041_1_1423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_300 (ec99905_2041_1_1144 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_300 (ec99905_2041_1_534 e) (ec99905_2041_1_1144 e) (ec99905_2041_1_1412 e)

private theorem ec99905_2041_1_1424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_534 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_300) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_300 (ec99905_2041_1_534 e) (ec99905_2041_1_1144 e) (ec99905_2041_1_1412 e)

private theorem ec99905_2041_1_1425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_643 (ec99905_2041_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_2041_1_223 (ec99905_2041_1_996 e) (Nat.add ec99905_2041_1_826 ec99905_2041_1_814) ec99905_2041_1_643 (ec99905_2041_1_583 e) (Nat.add ec99905_2041_1_417 ec99905_2041_1_492) (ec99905_2041_1_257 ec99905_2041_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_1043 e) ec99905_2041_1_139 ec99905_2041_1_544 ec99905_2041_1_417 ec99905_2041_1_492 (ec99905_2041_1_1044 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)) (ec99905_2041_1_1053 e ec99905_2041_1_530 ec99905_2041_1_446 (nat_lit 64) (ec99905_2041_1_1044 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e)))) (ec99905_2041_1_1042 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_2041_1_1052 e ec99905_2041_1_826 ec99905_2041_1_814 Bool.true Bool.true (ec99905_2041_1_1052 e ec99905_2041_1_497 ec99905_2041_1_672 Bool.false Bool.true (ec99905_2041_1_1051 e ec99905_2041_1_443 Bool.false (nat_lit 9) (ec99905_2041_1_1055 e ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_393 (nat_lit 0) (ec99905_2041_1_1042 e ec99905_2041_1_39 ec99905_2041_1_139 ec99905_2041_1_330 (ec99905_2041_1_1278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_2041_1_1043 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_2041_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_2041_1_1051 e ec99905_2041_1_633 Bool.true (nat_lit 63) (ec99905_2041_1_1058 e ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_477 ec99905_2041_1_414 (ec99905_2041_1_1056 e ec99905_2041_1_530 ec99905_2041_1_426 (nat_lit 10) (ec99905_2041_1_1042 e ec99905_2041_1_60 ec99905_2041_1_530 ec99905_2041_1_555 (ec99905_2041_1_1240 e))) (ec99905_2041_1_1053 e ec99905_2041_1_88 ec99905_2041_1_289 (nat_lit 7) (ec99905_2041_1_1311 e)) ec99905_2041_1_1380))) (ec99905_2041_1_1052 e ec99905_2041_1_673 ec99905_2041_1_455 Bool.false Bool.true (ec99905_2041_1_1051 e ec99905_2041_1_630 Bool.false (nat_lit 9) (ec99905_2041_1_1055 e ec99905_2041_1_169 (ec99905_2041_1_583 e) ec99905_2041_1_386 ec99905_2041_1_480 (ec99905_2041_1_1056 e ec99905_2041_1_88 ec99905_2041_1_301 (nat_lit 100000) (ec99905_2041_1_1042 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_2041_1_1299 e))) (ec99905_2041_1_1044 e ec99905_2041_1_107 (ec99905_2041_1_583 e) ec99905_2041_1_824 (ec99905_2041_1_1050 e)) (ec99905_2041_1_1391 e ec_h0))) (ec99905_2041_1_1051 e ec99905_2041_1_422 Bool.true (nat_lit 999551) (ec99905_2041_1_1058 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_289 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_1043 e)) (ec99905_2041_1_1311 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_2041_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_690 e) (ec99905_2041_1_623 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1106 ec99905_2041_1_862) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_623 e) (ec99905_2041_1_690 e) ec99905_2041_1_1106 ec99905_2041_1_862 (ec99905_2041_1_1317 e (ec99905_2041_1_576 e) (ec99905_2041_1_63 e) ec99905_2041_1_878 ec99905_2041_1_890 (ec99905_2041_1_1313 e ec99905_2041_1_603 (ec99905_2041_1_576 e) (ec99905_2041_1_1297 e) (ec99905_2041_1_1386 e)) (ec99905_2041_1_1313 e ec99905_2041_1_616 (ec99905_2041_1_63 e) (ec99905_2041_1_1303 e) (ec99905_2041_1_1316 e))) (ec99905_2041_1_1314 e ec99905_2041_1_580 (ec99905_2041_1_690 e) (ec99905_2041_1_1287 e) (ec99905_2041_1_1392 e))

private theorem ec99905_2041_1_1427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1106 ec99905_2041_1_862) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1426 e (ec99905_2041_1_1156 e ec_h0)

private theorem ec99905_2041_1_1428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_263 e) ec99905_2041_1_688 → @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_819 ec99905_2041_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1369 e (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) ec99905_2041_1_819 ec99905_2041_1_688 (ec99905_2041_1_1413 e)

private theorem ec99905_2041_1_1429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_545 e) ec99905_2041_1_156 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_545 e) ec99905_2041_1_156) (ec99905_2041_1_583 e) ec99905_2041_1_643 (ec99905_2041_1_76 (nat_lit 64) (ec99905_2041_1_545 e) ec99905_2041_1_88 (ec99905_2041_1_920 e ec_h0)) (ec99905_2041_1_1425 e ec_h0)

private theorem ec99905_2041_1_1430 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_2041_1_545 e) ec99905_2041_1_156 (ec99905_2041_1_1429 e ec_h0)

private theorem ec99905_2041_1_1433 :
    @LT.lt Real Real.instLT ec99905_2041_1_91 ec99905_2041_1_150 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 109096) ec99905_2041_1_232 ec99905_2041_1_762 (Nat.add ec99905_2041_1_671 ec99905_2041_1_1012) ec99905_2041_1_91 ec99905_2041_1_150 (Nat.mul (nat_lit 2560) ec99905_2041_1_397) (Nat.mul (nat_lit 5957) ec99905_2041_1_279) (ec99905_2041_1_853 ec99905_2041_1_42 ec99905_2041_1_397 (nat_lit 2560) (ec99905_2041_1_840 ec99905_2041_1_30 ec99905_2041_1_42 ec99905_2041_1_340 ec99905_2041_1_1207)) (ec99905_2041_1_850 ec99905_2041_1_88 ec99905_2041_1_279 (nat_lit 5957) (ec99905_2041_1_842 (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109096)) ec99905_2041_1_1260)) (nat_lit 1) ((by decide +kernel)) ec99905_2041_1_1416

private theorem ec99905_2041_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_1129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_465) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_465 (ec99905_2041_1_1129 e) (ec99905_2041_1_1263 e) (ec99905_2041_1_1414 e)

private theorem ec99905_2041_1_1437 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_1129 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_465) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_465 (ec99905_2041_1_1129 e) (ec99905_2041_1_1263 e) (ec99905_2041_1_1414 e)

private theorem ec99905_2041_1_1438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_465 (ec99905_2041_1_1263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_465 (ec99905_2041_1_1129 e) (ec99905_2041_1_1263 e) (ec99905_2041_1_1414 e)

private theorem ec99905_2041_1_1439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_494 e) ec99905_2041_1_736 → @LE.le Real Real.instLE (ec99905_2041_1_917 e) (ec99905_2041_1_494 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_797 ec99905_2041_1_736) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1349 e (ec99905_2041_1_917 e) (ec99905_2041_1_494 e) ec99905_2041_1_797 ec99905_2041_1_736 (ec99905_2041_1_1419 e)

private theorem ec99905_2041_1_1440 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) ec99905_2041_1_537 ec99905_2041_1_734 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_917 e) ec99905_2041_1_537) (Nat.add ec99905_2041_1_801 ec99905_2041_1_734) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1350 e (ec99905_2041_1_917 e) ec99905_2041_1_537 ec99905_2041_1_801 ec99905_2041_1_734 (ec99905_2041_1_1420 e)

private theorem ec99905_2041_1_1441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_548 e)) ec99905_2041_1_769 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_548 e))) (Nat.add ec99905_2041_1_755 ec99905_2041_1_769) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1317 e (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) ec99905_2041_1_755 ec99905_2041_1_769 (ec99905_2041_1_1424 e)

private theorem ec99905_2041_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_540 e) ec99905_2041_1_774 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_540 e)) (Nat.add ec99905_2041_1_756 ec99905_2041_1_774) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1325 e (ec99905_2041_1_534 e) (ec99905_2041_1_540 e) ec99905_2041_1_756 ec99905_2041_1_774 (ec99905_2041_1_1422 e)

private theorem ec99905_2041_1_1443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_691 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_187) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_187 (ec99905_2041_1_691 e) (ec99905_2041_1_1054 e) (ec99905_2041_1_1423 e)

private theorem ec99905_2041_1_1444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_187 (ec99905_2041_1_1054 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_187 (ec99905_2041_1_691 e) (ec99905_2041_1_1054 e) (ec99905_2041_1_1423 e)

private theorem ec99905_2041_1_1445 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_691 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_187) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_187 (ec99905_2041_1_691 e) (ec99905_2041_1_1054 e) (ec99905_2041_1_1423 e)

private theorem ec99905_2041_1_1446 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_1079 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_427) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_427 (ec99905_2041_1_1079 e) (ec99905_2041_1_1257 e) (ec99905_2041_1_1418 e)

private theorem ec99905_2041_1_1447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_427 (ec99905_2041_1_1257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_427 (ec99905_2041_1_1079 e) (ec99905_2041_1_1257 e) (ec99905_2041_1_1418 e)

private theorem ec99905_2041_1_1448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_1079 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_427) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_427 (ec99905_2041_1_1079 e) (ec99905_2041_1_1257 e) (ec99905_2041_1_1418 e)

private theorem ec99905_2041_1_1450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1169 Bool.false (nat_lit 19) (ec99905_2041_1_1427 e ec_h0)

private theorem ec99905_2041_1_1457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_712 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_131 (ec99905_2041_1_712 e) (ec99905_2041_1_825 e) (ec99905_2041_1_1444 e)

private theorem ec99905_2041_1_1458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_712 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_131) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_131 (ec99905_2041_1_712 e) (ec99905_2041_1_825 e) (ec99905_2041_1_1444 e)

private theorem ec99905_2041_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_131 (ec99905_2041_1_825 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_131 (ec99905_2041_1_712 e) (ec99905_2041_1_825 e) (ec99905_2041_1_1444 e)

private theorem ec99905_2041_1_1460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_775 e) ec99905_2041_1_1030 → @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_751 ec99905_2041_1_1030) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1326 e (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) ec99905_2041_1_751 ec99905_2041_1_1030 (ec99905_2041_1_1443 e)

private theorem ec99905_2041_1_1461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_705 e) (ec99905_2041_1_692 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_841 ec99905_2041_1_833) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_692 e) (ec99905_2041_1_705 e) ec99905_2041_1_841 ec99905_2041_1_833 (ec99905_2041_1_1313 e ec99905_2041_1_542 (ec99905_2041_1_692 e) (ec99905_2041_1_1276 e) (ec99905_2041_1_1395 e)) (ec99905_2041_1_1314 e ec99905_2041_1_525 (ec99905_2041_1_705 e) (ec99905_2041_1_1266 e) (ec99905_2041_1_1397 e))

private theorem ec99905_2041_1_1462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_841 ec99905_2041_1_833) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1461 e (ec99905_2041_1_591 e)

private theorem ec99905_2041_1_1463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_439 (ec99905_2041_1_1242 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_439 (ec99905_2041_1_534 e) (ec99905_2041_1_1242 e) (ec99905_2041_1_1438 e)

private theorem ec99905_2041_1_1464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_534 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_439) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_439 (ec99905_2041_1_534 e) (ec99905_2041_1_1242 e) (ec99905_2041_1_1438 e)

private theorem ec99905_2041_1_1465 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_534 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_439) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_439 (ec99905_2041_1_534 e) (ec99905_2041_1_1242 e) (ec99905_2041_1_1438 e)

private theorem ec99905_2041_1_1466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_1082 e) ec99905_2041_1_895 → @Eq Real (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_805 ec99905_2041_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1369 e (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) ec99905_2041_1_805 ec99905_2041_1_895 (ec99905_2041_1_1436 e)

private theorem ec99905_2041_1_1467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) ec99905_2041_1_42 ec99905_2041_1_845 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_1079 e) ec99905_2041_1_42) (Nat.add ec99905_2041_1_786 ec99905_2041_1_845) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1350 e (ec99905_2041_1_1079 e) ec99905_2041_1_42 ec99905_2041_1_786 ec99905_2041_1_845 (ec99905_2041_1_1448 e)

private theorem ec99905_2041_1_1468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_362 (ec99905_2041_1_1153 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_362 (ec99905_2041_1_1133 e) (ec99905_2041_1_1153 e) (ec99905_2041_1_1447 e)

private theorem ec99905_2041_1_1469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_1133 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_362 (ec99905_2041_1_1133 e) (ec99905_2041_1_1153 e) (ec99905_2041_1_1447 e)

private theorem ec99905_2041_1_1470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_1133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_362 (ec99905_2041_1_1133 e) (ec99905_2041_1_1153 e) (ec99905_2041_1_1447 e)

private theorem ec99905_2041_1_1471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_1029 e) ec99905_2041_1_1015 → @LE.le Real Real.instLE (ec99905_2041_1_1079 e) (ec99905_2041_1_1029 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_779 ec99905_2041_1_1015) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1349 e (ec99905_2041_1_1079 e) (ec99905_2041_1_1029 e) ec99905_2041_1_779 ec99905_2041_1_1015 (ec99905_2041_1_1446 e)

private theorem ec99905_2041_1_1472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1020 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1173 ec99905_2041_1_1020) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1173 ec99905_2041_1_1020 Bool.false Bool.true (ec99905_2041_1_1450 e ec_h0)

private theorem ec99905_2041_1_1475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) ec99905_2041_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_65 ec99905_2041_1_530 (ec99905_2041_1_559 e) (ec99905_2041_1_1459 e)

private theorem ec99905_2041_1_1476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_65 ec99905_2041_1_530 (ec99905_2041_1_559 e) (ec99905_2041_1_1459 e)

private theorem ec99905_2041_1_1477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_65 (ec99905_2041_1_559 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_65 ec99905_2041_1_530 (ec99905_2041_1_559 e) (ec99905_2041_1_1459 e)

private theorem ec99905_2041_1_1478 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) ec99905_2041_1_541 ec99905_2041_1_739 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_712 e) ec99905_2041_1_541) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1325 e (ec99905_2041_1_712 e) ec99905_2041_1_541 ec99905_2041_1_725 ec99905_2041_1_739 (ec99905_2041_1_1457 e)

private theorem ec99905_2041_1_1479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_691 e) ec99905_2041_1_748 → @Eq Real (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_726 ec99905_2041_1_748) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1326 e (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) ec99905_2041_1_726 ec99905_2041_1_748 (ec99905_2041_1_1458 e)

private theorem ec99905_2041_1_1481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1085) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1085 Bool.false (nat_lit 19) (ec99905_2041_1_1462 e)

private theorem ec99905_2041_1_1482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_278 (ec99905_2041_1_1100 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_278 (ec99905_2041_1_545 e) (ec99905_2041_1_1100 e) (ec99905_2041_1_1468 e)

private theorem ec99905_2041_1_1483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_545 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_278 (ec99905_2041_1_545 e) (ec99905_2041_1_1100 e) (ec99905_2041_1_1468 e)

private theorem ec99905_2041_1_1484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_545 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_278) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_278 (ec99905_2041_1_545 e) (ec99905_2041_1_1100 e) (ec99905_2041_1_1468 e)

private theorem ec99905_2041_1_1485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_548 e) ec99905_2041_1_812 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_548 e)) (Nat.add ec99905_2041_1_785 ec99905_2041_1_812) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1370 e (ec99905_2041_1_534 e) (ec99905_2041_1_548 e) ec99905_2041_1_785 ec99905_2041_1_812 (ec99905_2041_1_1464 e)

private theorem ec99905_2041_1_1486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_540 e)) ec99905_2041_1_828 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_540 e))) (Nat.add ec99905_2041_1_782 ec99905_2041_1_828) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_1363 e) (ec99905_2041_1_534 e) (ec99905_2041_1_540 e) ec99905_2041_1_782 ec99905_2041_1_828 (ec99905_2041_1_1465 e)

private theorem ec99905_2041_1_1487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 ec99905_2041_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e ec99905_2041_1_29 (ec99905_2041_1_138 e) ec99905_2041_1_308 (ec99905_2041_1_1477 e)

private theorem ec99905_2041_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 ec99905_2041_1_29) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e ec99905_2041_1_29 (ec99905_2041_1_138 e) ec99905_2041_1_308 (ec99905_2041_1_1477 e)

private theorem ec99905_2041_1_1489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) ec99905_2041_1_29 ec99905_2041_1_308 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1315 e ec99905_2041_1_29 (ec99905_2041_1_138 e) ec99905_2041_1_308 (ec99905_2041_1_1477 e)

private theorem ec99905_2041_1_1490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2041_1_530)) (Nat.mul (nat_lit 100) ec99905_2041_1_701) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1323 e ec99905_2041_1_530 ec99905_2041_1_701 (nat_lit 100) (ec99905_2041_1_1476 e)

private theorem ec99905_2041_1_1491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_2041_1_530) (Nat.mul (nat_lit 5) ec99905_2041_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1321 e ec99905_2041_1_530 ec99905_2041_1_702 (nat_lit 5) (ec99905_2041_1_1475 e)

private theorem ec99905_2041_1_1492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_389 (ec99905_2041_1_1206 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_389 (ec99905_2041_1_654 e) (ec99905_2041_1_1206 e) (ec99905_2041_1_1463 e)

private theorem ec99905_2041_1_1493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_654 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_389 (ec99905_2041_1_654 e) (ec99905_2041_1_1206 e) (ec99905_2041_1_1463 e)

private theorem ec99905_2041_1_1494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_654 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_389 (ec99905_2041_1_654 e) (ec99905_2041_1_1206 e) (ec99905_2041_1_1463 e)

private theorem ec99905_2041_1_1496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_1096 e) ec99905_2041_1_1067 → @Eq Real (ec99905_2041_1_1133 e) (ec99905_2041_1_1096 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_767 ec99905_2041_1_1067) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1353 e (ec99905_2041_1_1133 e) (ec99905_2041_1_1096 e) ec99905_2041_1_767 ec99905_2041_1_1067 (ec99905_2041_1_1470 e)

private theorem ec99905_2041_1_1497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_576 e) (ec99905_2041_1_63 e))) (Nat.add ec99905_2041_1_832 ec99905_2041_1_866) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_1342 e) (ec99905_2041_1_576 e) (ec99905_2041_1_63 e) ec99905_2041_1_832 ec99905_2041_1_866 (ec99905_2041_1_1343 e ec99905_2041_1_529 (ec99905_2041_1_576 e) (ec99905_2041_1_1302 e) (ec99905_2041_1_1400 e)) (ec99905_2041_1_1343 e ec99905_2041_1_575 (ec99905_2041_1_63 e) (ec99905_2041_1_1310 e) (ec99905_2041_1_1393 e))

private theorem ec99905_2041_1_1499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_867 ec99905_2041_1_843) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1373 e (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) ec99905_2041_1_867 ec99905_2041_1_843 (ec99905_2041_1_1365 e ec99905_2041_1_570 (ec99905_2041_1_545 e) (ec99905_2041_1_1307 e) (ec99905_2041_1_1394 e)) (ec99905_2041_1_1364 e ec99905_2041_1_549 (ec99905_2041_1_589 e) (ec99905_2041_1_1301 e) (ec99905_2041_1_1398 e))

private theorem ec99905_2041_1_1500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_867 ec99905_2041_1_843) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1499 e (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_1501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1062 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1094 ec99905_2041_1_1062) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1094 ec99905_2041_1_1062 Bool.false Bool.false (ec99905_2041_1_1481 e)

private theorem ec99905_2041_1_1503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_626 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1313 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28039050992038518462160)) (ec99905_2041_1_1489 e)

private theorem ec99905_2041_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_626 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1314 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28039050992038518462160)) (ec99905_2041_1_1489 e)

private theorem ec99905_2041_1_1505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_138 e))) (Nat.mul (nat_lit 10) ec99905_2041_1_683) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1323 e (ec99905_2041_1_138 e) ec99905_2041_1_683 (nat_lit 10) (ec99905_2041_1_1488 e)

private theorem ec99905_2041_1_1507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) ec99905_2041_1_170 ec99905_2041_1_693 → @LT.lt Real Real.instLT ec99905_2041_1_538 ec99905_2041_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_735 ec99905_2041_1_693) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1319 e ec99905_2041_1_538 ec99905_2041_1_170 ec99905_2041_1_735 ec99905_2041_1_693 (ec99905_2041_1_1490 e)

private theorem ec99905_2041_1_1508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_589 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_245) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_245 (ec99905_2041_1_589 e) (ec99905_2041_1_949 e) (ec99905_2041_1_1482 e)

private theorem ec99905_2041_1_1509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_245 (ec99905_2041_1_949 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_245 (ec99905_2041_1_589 e) (ec99905_2041_1_949 e) (ec99905_2041_1_1482 e)

private theorem ec99905_2041_1_1510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_589 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_245) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_245 (ec99905_2041_1_589 e) (ec99905_2041_1_949 e) (ec99905_2041_1_1482 e)

private theorem ec99905_2041_1_1511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_589 e) ec99905_2041_1_752 → @Eq Real (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_757 ec99905_2041_1_752) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1346 e (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) ec99905_2041_1_757 ec99905_2041_1_752 (ec99905_2041_1_1483 e)

private theorem ec99905_2041_1_1512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_691 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_314 (ec99905_2041_1_691 e) (ec99905_2041_1_1179 e) (ec99905_2041_1_1492 e)

private theorem ec99905_2041_1_1513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_314 (ec99905_2041_1_1179 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_314 (ec99905_2041_1_691 e) (ec99905_2041_1_1179 e) (ec99905_2041_1_1492 e)

private theorem ec99905_2041_1_1514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_691 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_314) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_314 (ec99905_2041_1_691 e) (ec99905_2041_1_1179 e) (ec99905_2041_1_1492 e)

private theorem ec99905_2041_1_1515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_1129 e) ec99905_2041_1_796 → @LT.lt Real Real.instLT (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_772 ec99905_2041_1_796) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) ec99905_2041_1_772 ec99905_2041_1_796 (ec99905_2041_1_1493 e)

private theorem ec99905_2041_1_1516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_690 e) ec99905_2041_1_813 → @Eq Real (ec99905_2041_1_690 e) (ec99905_2041_1_623 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1092 ec99905_2041_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1346 e (ec99905_2041_1_623 e) (ec99905_2041_1_690 e) ec99905_2041_1_1092 ec99905_2041_1_813 (ec99905_2041_1_1497 e)

private theorem ec99905_2041_1_1517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 1572863)) ec99905_2041_1_1098) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1098 Bool.false (nat_lit 1572863) (ec99905_2041_1_1500 e)

private theorem ec99905_2041_1_1518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_2041_1_88)) (Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_656) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1323 e ec99905_2041_1_88 ec99905_2041_1_656 (nat_lit 18446744073709551616) (ec99905_2041_1_1503 e)

private theorem ec99905_2041_1_1519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2041_1_88) (Nat.mul (nat_lit 70) ec99905_2041_1_651) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1321 e ec99905_2041_1_88 ec99905_2041_1_651 (nat_lit 70) (ec99905_2041_1_1504 e)

private theorem ec99905_2041_1_1520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.add ec99905_2041_1_505 ec99905_2041_1_388) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1250 e ec99905_2041_1_91 ec99905_2041_1_150 ec99905_2041_1_505 ec99905_2041_1_388 (ec99905_2041_1_1249 e ec99905_2041_1_42 ec99905_2041_1_483 (nat_lit 2560) (ec99905_2041_1_1244 e ec99905_2041_1_123 ec99905_2041_1_42 (ec99905_2041_1_1235 e) (ec99905_2041_1_1248 e))) (ec99905_2041_1_1259 e (nat_lit 5957) (ec99905_2041_1_1387 e)) ec99905_2041_1_1433

private theorem ec99905_2041_1_1521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_548 e) ec99905_2041_1_766 → @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_766) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1328 e (ec99905_2041_1_548 e) ec99905_2041_1_718 ec99905_2041_1_766 (ec99905_2041_1_1505 e)

private theorem ec99905_2041_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_576 e) ec99905_2041_1_876 → @Eq Real (ec99905_2041_1_576 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1328 e (ec99905_2041_1_576 e) ec99905_2041_1_718 ec99905_2041_1_876 (ec99905_2041_1_1505 e)

private theorem ec99905_2041_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2041_1_42 ec99905_2041_1_287 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_839 ec99905_2041_1_1110) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1353 e ec99905_2041_1_42 ec99905_2041_1_287 ec99905_2041_1_839 ec99905_2041_1_1110 (ec99905_2041_1_1343 e ec99905_2041_1_543 ec99905_2041_1_42 (ec99905_2041_1_1306 e) (ec99905_2041_1_1396 e)) (ec99905_2041_1_1350 e ec99905_2041_1_95 ec99905_2041_1_46 ec99905_2041_1_885 ec99905_2041_1_887 (ec99905_2041_1_1347 e ec99905_2041_1_45 ec99905_2041_1_875 (nat_lit 1) (ec99905_2041_1_1345 e ec99905_2041_1_602 ec99905_2041_1_45 (ec99905_2041_1_1331 e) (ec99905_2041_1_1388 e))) (ec99905_2041_1_1345 e ec99905_2041_1_613 ec99905_2041_1_46 (ec99905_2041_1_1334 e) (ec99905_2041_1_1341 e)))

private theorem ec99905_2041_1_1524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_839 ec99905_2041_1_1110) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1523 e ec99905_2041_1_350

private theorem ec99905_2041_1_1526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_494 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_118 (ec99905_2041_1_494 e) (ec99905_2041_1_820 e) (ec99905_2041_1_1509 e)

private theorem ec99905_2041_1_1527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_494 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_118) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_118 (ec99905_2041_1_494 e) (ec99905_2041_1_820 e) (ec99905_2041_1_1509 e)

private theorem ec99905_2041_1_1528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_118 (ec99905_2041_1_820 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_118 (ec99905_2041_1_494 e) (ec99905_2041_1_820 e) (ec99905_2041_1_1509 e)

private theorem ec99905_2041_1_1529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_138 e) ec99905_2041_1_696 → @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_743 ec99905_2041_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1349 e (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) ec99905_2041_1_743 ec99905_2041_1_696 (ec99905_2041_1_1510 e)

private theorem ec99905_2041_1_1530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.mul (Nat.succ (nat_lit 24)) ec99905_2041_1_670) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1251 e ec99905_2041_1_670 Bool.true (nat_lit 24) (ec99905_2041_1_1520 e)

private theorem ec99905_2041_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add (nat_lit 0) ec99905_2041_1_651) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1319 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_1312 e)) (ec99905_2041_1_1504 e)

private theorem ec99905_2041_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add (nat_lit 0) ec99905_2041_1_651) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1535 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_2041_1_1537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_545 e) ec99905_2041_1_815 → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_681 ec99905_2041_1_815) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1319 e ec99905_2041_1_156 (ec99905_2041_1_545 e) ec99905_2041_1_681 ec99905_2041_1_815 (ec99905_2041_1_1518 e)

private theorem ec99905_2041_1_1538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) ec99905_2041_1_983 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1247 e) (Nat.add ec99905_2041_1_699 ec99905_2041_1_983) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1253 e ec99905_2041_1_699 ec99905_2041_1_983 Bool.true Bool.true (ec99905_2041_1_1530 e)

private theorem ec99905_2041_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_712 e) ec99905_2041_1_749 → @Eq Real (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_760 ec99905_2041_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1373 e (ec99905_2041_1_691 e) (ec99905_2041_1_712 e) ec99905_2041_1_760 ec99905_2041_1_749 (ec99905_2041_1_1512 e)

private theorem ec99905_2041_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_712 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_210 (ec99905_2041_1_712 e) (ec99905_2041_1_1141 e) (ec99905_2041_1_1513 e)

private theorem ec99905_2041_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_712 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_210) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_210 (ec99905_2041_1_712 e) (ec99905_2041_1_1141 e) (ec99905_2041_1_1513 e)

private theorem ec99905_2041_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_210 (ec99905_2041_1_1141 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_210 (ec99905_2041_1_712 e) (ec99905_2041_1_1141 e) (ec99905_2041_1_1513 e)

private theorem ec99905_2041_1_1544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1168 Bool.false (nat_lit 25599) (ec99905_2041_1_1524 e)

private theorem ec99905_2041_1_1545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_79 ec99905_2041_1_530 (ec99905_2041_1_553 e) (ec99905_2041_1_1528 e)

private theorem ec99905_2041_1_1546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) ec99905_2041_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_79 ec99905_2041_1_530 (ec99905_2041_1_553 e) (ec99905_2041_1_1528 e)

private theorem ec99905_2041_1_1547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_79 (ec99905_2041_1_553 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_79 ec99905_2041_1_530 (ec99905_2041_1_553 e) (ec99905_2041_1_1528 e)

private theorem ec99905_2041_1_1548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) ec99905_2041_1_1033 → @Eq Real (ec99905_2041_1_494 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_727 ec99905_2041_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1353 e (ec99905_2041_1_494 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) ec99905_2041_1_727 ec99905_2041_1_1033 (ec99905_2041_1_1526 e)

private theorem ec99905_2041_1_1549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_805 ec99905_2041_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1466 e (ec99905_2041_1_1372 e (ec99905_2041_1_1077 e) ec99905_2041_1_889 (nat_lit 10) (ec99905_2041_1_1389 e))

private theorem ec99905_2041_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 7009762748009629614009)) ec99905_2041_1_677) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_677 Bool.true (nat_lit 7009762748009629614009) (ec99905_2041_1_1536 e)

private theorem ec99905_2041_1_1551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_818 ec99905_2041_1_800) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_545 e) (ec99905_2041_1_589 e) ec99905_2041_1_818 ec99905_2041_1_800 (ec99905_2041_1_1313 e ec99905_2041_1_499 (ec99905_2041_1_545 e) (ec99905_2041_1_1258 e) (ec99905_2041_1_1399 e)) (ec99905_2041_1_1314 e ec99905_2041_1_464 (ec99905_2041_1_589 e) (ec99905_2041_1_1231 e) (ec99905_2041_1_1402 e))

private theorem ec99905_2041_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_818 ec99905_2041_1_800) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1551 e (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_1553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_805 ec99905_2041_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1549 e (ec99905_2041_1_1272 e)

private theorem ec99905_2041_1_1554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_712 e))) (Nat.mul (nat_lit 65536) ec99905_2041_1_744) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e (ec99905_2041_1_712 e) ec99905_2041_1_744 (nat_lit 65536) (ec99905_2041_1_1542 e)

private theorem ec99905_2041_1_1555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 ec99905_2041_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e ec99905_2041_1_4 (ec99905_2041_1_138 e) ec99905_2041_1_311 (ec99905_2041_1_1547 e)

private theorem ec99905_2041_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) ec99905_2041_1_4 ec99905_2041_1_311 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1344 e ec99905_2041_1_4 (ec99905_2041_1_138 e) ec99905_2041_1_311 (ec99905_2041_1_1547 e)

private theorem ec99905_2041_1_1557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 ec99905_2041_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e ec99905_2041_1_4 (ec99905_2041_1_138 e) ec99905_2041_1_311 (ec99905_2041_1_1547 e)

private theorem ec99905_2041_1_1558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_108 (ec99905_2041_1_916 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_108 (ec99905_2041_1_907 e) (ec99905_2041_1_916 e) (ec99905_2041_1_1543 e)

private theorem ec99905_2041_1_1559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_907 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_108 (ec99905_2041_1_907 e) (ec99905_2041_1_916 e) (ec99905_2041_1_1543 e)

private theorem ec99905_2041_1_1560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_907 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_108 (ec99905_2041_1_907 e) (ec99905_2041_1_916 e) (ec99905_2041_1_1543 e)

private theorem ec99905_2041_1_1561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_2041_1_530) (Nat.mul (nat_lit 595) ec99905_2041_1_706) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1357 e (nat_lit 595) (ec99905_2041_1_1546 e)

private theorem ec99905_2041_1_1562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_2041_1_530)) (Nat.mul (nat_lit 100) ec99905_2041_1_714) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1348 e ec99905_2041_1_530 ec99905_2041_1_714 (nat_lit 100) (ec99905_2041_1_1545 e)

private theorem ec99905_2041_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_2041_1_530) (Nat.mul (nat_lit 1) ec99905_2041_1_706) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1357 e (nat_lit 1) (ec99905_2041_1_1546 e)

private theorem ec99905_2041_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1061 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1172 ec99905_2041_1_1061) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1172 ec99905_2041_1_1061 Bool.false Bool.false (ec99905_2041_1_1544 e)

private theorem ec99905_2041_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 379)) ec99905_2041_1_1064) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1064 Bool.false (nat_lit 379) (ec99905_2041_1_1552 e)

private theorem ec99905_2041_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1171 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_724 ec99905_2041_1_1171) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_724 ec99905_2041_1_1171 Bool.true Bool.true (ec99905_2041_1_1550 e)

private theorem ec99905_2041_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_636 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1343 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17000519338330722773639600)) (ec99905_2041_1_1556 e)

private theorem ec99905_2041_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_636 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1345 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17000519338330722773639600)) (ec99905_2041_1_1556 e)

private theorem ec99905_2041_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_138 e))) (Nat.mul (nat_lit 10) ec99905_2041_1_689) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1348 e (ec99905_2041_1_138 e) ec99905_2041_1_689 (nat_lit 10) (ec99905_2041_1_1555 e)

private theorem ec99905_2041_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1095 ec99905_2041_1_1142) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1095 ec99905_2041_1_1142 Bool.false Bool.false (ec99905_2041_1_1553 e)

private theorem ec99905_2041_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_63 e) ec99905_2041_1_854 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) (Nat.add ec99905_2041_1_696 ec99905_2041_1_854) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1350 e (ec99905_2041_1_138 e) (ec99905_2041_1_63 e) ec99905_2041_1_696 ec99905_2041_1_854 (ec99905_2041_1_1557 e)

private theorem ec99905_2041_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) ec99905_2041_1_170 ec99905_2041_1_679 → @LT.lt Real Real.instLT ec99905_2041_1_538 ec99905_2041_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_741 ec99905_2041_1_679) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1351 e ec99905_2041_1_538 ec99905_2041_1_170 ec99905_2041_1_741 ec99905_2041_1_679 (ec99905_2041_1_1562 e)

private theorem ec99905_2041_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_676 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_66) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_66 (ec99905_2041_1_676 e) (ec99905_2041_1_556 e) (ec99905_2041_1_1558 e)

private theorem ec99905_2041_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_676 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_66) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_66 (ec99905_2041_1_676 e) (ec99905_2041_1_556 e) (ec99905_2041_1_1558 e)

private theorem ec99905_2041_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_66 (ec99905_2041_1_556 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_66 (ec99905_2041_1_676 e) (ec99905_2041_1_556 e) (ec99905_2041_1_1558 e)

private theorem ec99905_2041_1_1577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e))) (Nat.mul (nat_lit 2) ec99905_2041_1_728) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e (ec99905_2041_1_907 e) ec99905_2041_1_728 (nat_lit 2) (ec99905_2041_1_1560 e)

private theorem ec99905_2041_1_1578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_697 e ec99905_2041_1_161) ec99905_2041_1_934 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_712 e)) (ec99905_2041_1_697 e ec99905_2041_1_161) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_754 ec99905_2041_1_934) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_712 e)) (ec99905_2041_1_697 e ec99905_2041_1_161) ec99905_2041_1_754 ec99905_2041_1_934 (ec99905_2041_1_1554 e)

private theorem ec99905_2041_1_1579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_576 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1522 e (ec99905_2041_1_1314 e ec99905_2041_1_603 (ec99905_2041_1_576 e) (ec99905_2041_1_1297 e) (ec99905_2041_1_1386 e))

private theorem ec99905_2041_1_1580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_876) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1579 e (ec99905_2041_1_493 e)

private theorem ec99905_2041_1_1581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_2041_1_88) (Nat.mul (nat_lit 70) ec99905_2041_1_657) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1347 e ec99905_2041_1_88 ec99905_2041_1_657 (nat_lit 70) (ec99905_2041_1_1569 e)

private theorem ec99905_2041_1_1582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_2041_1_88)) (Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_650) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1348 e ec99905_2041_1_88 ec99905_2041_1_650 (nat_lit 18446744073709551616) (ec99905_2041_1_1568 e)

private theorem ec99905_2041_1_1583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_576 e) ec99905_2041_1_830 → @Eq Real (ec99905_2041_1_576 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_708 ec99905_2041_1_830) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1346 e (ec99905_2041_1_263 e) (ec99905_2041_1_576 e) ec99905_2041_1_708 ec99905_2041_1_830 (ec99905_2041_1_1570 e)

private theorem ec99905_2041_1_1584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) ec99905_2041_1_20 (ec99905_2041_1_399 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1366 e ec99905_2041_1_20 ec99905_2041_1_88 (ec99905_2041_1_399 e) (ec99905_2041_1_1576 e)

private theorem ec99905_2041_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_2041_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 ec99905_2041_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e ec99905_2041_1_20 ec99905_2041_1_88 (ec99905_2041_1_399 e) (ec99905_2041_1_1576 e)

private theorem ec99905_2041_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) ec99905_2041_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 ec99905_2041_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e ec99905_2041_1_20 ec99905_2041_1_88 (ec99905_2041_1_399 e) (ec99905_2041_1_1576 e)

private theorem ec99905_2041_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) (ec99905_2041_1_676 e))) (Nat.mul (nat_lit 32) ec99905_2041_1_713) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e (ec99905_2041_1_676 e) ec99905_2041_1_713 (nat_lit 32) (ec99905_2041_1_1574 e)

private theorem ec99905_2041_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) ec99905_2041_1_161 ec99905_2041_1_711 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) ec99905_2041_1_161) (Nat.add ec99905_2041_1_709 ec99905_2041_1_711) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1377 e ec99905_2041_1_161 ec99905_2041_1_709 ec99905_2041_1_711 (ec99905_2041_1_1575 e)

private theorem ec99905_2041_1_1589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_907 e) ec99905_2041_1_737 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) (ec99905_2041_1_907 e)) (Nat.add ec99905_2041_1_709 ec99905_2041_1_737) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1377 e (ec99905_2041_1_907 e) ec99905_2041_1_709 ec99905_2041_1_737 (ec99905_2041_1_1575 e)

private theorem ec99905_2041_1_1592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1049) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1049 Bool.false (nat_lit 19) (ec99905_2041_1_1580 e)

private theorem ec99905_2041_1_1593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_1079 e) ec99905_2041_1_42) (Nat.add ec99905_2041_1_786 ec99905_2041_1_845) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1467 e (ec99905_2041_1_1345 e ec99905_2041_1_543 ec99905_2041_1_42 (ec99905_2041_1_1306 e) (ec99905_2041_1_1396 e))

private theorem ec99905_2041_1_1594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add (nat_lit 0) ec99905_2041_1_657) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1351 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_1342 e)) (ec99905_2041_1_1569 e)

private theorem ec99905_2041_1_1595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add (nat_lit 0) ec99905_2041_1_657) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1594 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_2041_1_1596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (ec99905_2041_1_545 e) ec99905_2041_1_759 → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_687 ec99905_2041_1_759) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1351 e ec99905_2041_1_156 (ec99905_2041_1_545 e) ec99905_2041_1_687 ec99905_2041_1_759 (ec99905_2041_1_1582 e)

private theorem ec99905_2041_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (ec99905_2041_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_2041_1_634 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1364 e (nat_lit 1) (ec99905_2041_1_138 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116056878683004400840999208)) (ec99905_2041_1_1584 e)

private theorem ec99905_2041_1_1598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_138 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_2041_1_634 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1365 e (nat_lit 1) (ec99905_2041_1_138 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116056878683004400840999208)) (ec99905_2041_1_1584 e)

private theorem ec99905_2041_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_2041_1_88) (Nat.mul (nat_lit 1048576) ec99905_2041_1_682) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1372 e ec99905_2041_1_88 ec99905_2041_1_682 (nat_lit 1048576) (ec99905_2041_1_1586 e)

private theorem ec99905_2041_1_1600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_2041_1_88)) (Nat.mul (nat_lit 18446744073709551616) ec99905_2041_1_686) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e ec99905_2041_1_88 ec99905_2041_1_686 (nat_lit 18446744073709551616) (ec99905_2041_1_1585 e)

private theorem ec99905_2041_1_1601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_654 e) ec99905_2041_1_773 → @LT.lt Real Real.instLT (ec99905_2041_1_715 e) (ec99905_2041_1_654 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_731 ec99905_2041_1_773) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e (ec99905_2041_1_715 e) (ec99905_2041_1_654 e) ec99905_2041_1_731 ec99905_2041_1_773 (ec99905_2041_1_1587 e)

private theorem ec99905_2041_1_1602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 4250129834582680692248909)) ec99905_2041_1_680) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_680 Bool.true (nat_lit 4250129834582680692248909) (ec99905_2041_1_1595 e)

private theorem ec99905_2041_1_1606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add (nat_lit 0) ec99905_2041_1_682) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_682 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_1363 e)) (ec99905_2041_1_1586 e)

private theorem ec99905_2041_1_1607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add (nat_lit 0) ec99905_2041_1_682) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1606 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_2041_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec99905_2041_1_138 e))) (Nat.mul (nat_lit 11) ec99905_2041_1_652) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1368 e (ec99905_2041_1_138 e) ec99905_2041_1_652 (nat_lit 11) (ec99905_2041_1_1598 e)

private theorem ec99905_2041_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_2041_1_138 e)) (Nat.mul (nat_lit 10) ec99905_2041_1_664) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1372 e (ec99905_2041_1_138 e) ec99905_2041_1_664 (nat_lit 10) (ec99905_2041_1_1597 e)

private theorem ec99905_2041_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_540 e) ec99905_2041_1_827 → @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_652 ec99905_2041_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1373 e (ec99905_2041_1_138 e) (ec99905_2041_1_540 e) ec99905_2041_1_652 ec99905_2041_1_827 (ec99905_2041_1_1598 e)

private theorem ec99905_2041_1_1611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_545 e) ec99905_2041_1_855 → @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_710 ec99905_2041_1_855) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1371 e ec99905_2041_1_156 (ec99905_2041_1_545 e) ec99905_2041_1_710 ec99905_2041_1_855 (ec99905_2041_1_1600 e)

private theorem ec99905_2041_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_2041_1_45 ec99905_2041_1_530 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_879 ec99905_2041_1_706) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1353 e ec99905_2041_1_45 ec99905_2041_1_530 ec99905_2041_1_879 ec99905_2041_1_706 (ec99905_2041_1_1343 e ec99905_2041_1_602 ec99905_2041_1_45 (ec99905_2041_1_1331 e) (ec99905_2041_1_1388 e)) (ec99905_2041_1_1546 e)

private theorem ec99905_2041_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_879 ec99905_2041_1_706) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1612 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_2041_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_540 e)) (Nat.add ec99905_2041_1_756 ec99905_2041_1_774) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1442 e (ec99905_2041_1_1314 e ec99905_2041_1_436 (ec99905_2041_1_540 e) (ec99905_2041_1_1194 e) (ec99905_2041_1_1404 e))

private theorem ec99905_2041_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_2041_1_92 ec99905_2041_1_546 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_892 ec99905_2041_1_732) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1349 e ec99905_2041_1_92 ec99905_2041_1_546 ec99905_2041_1_892 ec99905_2041_1_732 (ec99905_2041_1_1348 e ec99905_2041_1_46 ec99905_2041_1_888 (nat_lit 256) (ec99905_2041_1_1343 e ec99905_2041_1_613 ec99905_2041_1_46 (ec99905_2041_1_1334 e) (ec99905_2041_1_1341 e))) (ec99905_2041_1_1561 e)

private theorem ec99905_2041_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_943 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_721 ec99905_2041_1_943) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_721 ec99905_2041_1_943 Bool.true Bool.true (ec99905_2041_1_1602 e)

private theorem ec99905_2041_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_892 ec99905_2041_1_732) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1615 e ec99905_2041_1_358

private theorem ec99905_2041_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 29014219670751100180365311)) ec99905_2041_1_716) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_716 Bool.true (nat_lit 29014219670751100180365311) (ec99905_2041_1_1607 e)

private theorem ec99905_2041_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1048) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1048 Bool.false (nat_lit 25599) (ec99905_2041_1_1613 e)

private theorem ec99905_2041_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_692 e) ec99905_2041_1_877 → @LE.le Real Real.instLE (ec99905_2041_1_262 e) (ec99905_2041_1_692 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_695 ec99905_2041_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1374 e (ec99905_2041_1_262 e) (ec99905_2041_1_692 e) ec99905_2041_1_695 ec99905_2041_1_877 (ec99905_2041_1_1608 e)

private theorem ec99905_2041_1_1621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_548 e))) (Nat.add ec99905_2041_1_755 ec99905_2041_1_769) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1441 e (ec99905_2041_1_1411 e)

private theorem ec99905_2041_1_1622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_2041_1_1066) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1066 Bool.false (nat_lit 99) (ec99905_2041_1_1617 e)

private theorem ec99905_2041_1_1624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_540 e))) (Nat.add ec99905_2041_1_782 ec99905_2041_1_828) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1486 e (ec99905_2041_1_1365 e ec99905_2041_1_527 (ec99905_2041_1_540 e) (ec99905_2041_1_1295 e) (ec99905_2041_1_1401 e))

private theorem ec99905_2041_1_1625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (ec99905_2041_1_692 e) ec99905_2041_1_837 → @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1014 ec99905_2041_1_837) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1322 e (ec99905_2041_1_784 e) (ec99905_2041_1_692 e) ec99905_2041_1_1014 ec99905_2041_1_837 (ec99905_2041_1_1621 e)

private theorem ec99905_2041_1_1626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1101 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_742 ec99905_2041_1_1101) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_742 ec99905_2041_1_1101 Bool.true Bool.false (ec99905_2041_1_1618 e)

private theorem ec99905_2041_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_799 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1320 e (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) ec99905_2041_1_799 ec99905_2041_1_685 (ec99905_2041_1_1313 e ec99905_2041_1_464 (ec99905_2041_1_589 e) (ec99905_2041_1_1231 e) (ec99905_2041_1_1402 e)) (ec99905_2041_1_1487 e)

private theorem ec99905_2041_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1102 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1076 ec99905_2041_1_1102) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1076 ec99905_2041_1_1102 Bool.false Bool.true (ec99905_2041_1_1622 e)

private theorem ec99905_2041_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_799 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1627 e (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) (Nat.add ec99905_2041_1_696 ec99905_2041_1_854) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1572 e (ec99905_2041_1_1345 e ec99905_2041_1_575 (ec99905_2041_1_63 e) (ec99905_2041_1_1310 e) (ec99905_2041_1_1393 e))

private theorem ec99905_2041_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_2041_1_690 e) (ec99905_2041_1_1133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_817 ec99905_2041_1_770) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1417 e (ec99905_2041_1_1469 e)

private theorem ec99905_2041_1_1632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_681 ec99905_2041_1_815) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1537 e (ec99905_2041_1_1314 e ec99905_2041_1_499 (ec99905_2041_1_545 e) (ec99905_2041_1_1258 e) (ec99905_2041_1_1399 e))

private theorem ec99905_2041_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (Nat.add (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec99905_2041_1_728) ec99905_2041_1_889)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) s → @LE.le Real Real.instLE (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) ec99905_2041_1_889 (Nat.mul (nat_lit 2) ec99905_2041_1_728) (ec99905_2041_1_1389 e) (ec99905_2041_1_1577 e)

private theorem ec99905_2041_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (Nat.add (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) (Nat.mul (Nat.succ (nat_lit 9)) (Nat.add (Nat.mul (nat_lit 2) ec99905_2041_1_728) ec99905_2041_1_889)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) s → @LE.le Real Real.instLE (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1633 e (nat_lit 9)

private theorem ec99905_2041_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) s → @LE.le Real Real.instLE (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1634 e ((by decide +kernel))

private theorem ec99905_2041_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116056878683004400840999208) ec99905_2041_1_634 (ec99905_2041_1_1359 e)) (Nat.add ec99905_2041_1_1339 ec99905_2041_1_1356) Bool.true → @LE.le Real Real.instLE (ec99905_2041_1_1077 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1635 e Bool.true

private theorem ec99905_2041_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (ec99905_2041_1_691 e) ec99905_2041_1_758 → @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1065 ec99905_2041_1_758) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1373 e (ec99905_2041_1_775 e) (ec99905_2041_1_691 e) ec99905_2041_1_1065 ec99905_2041_1_758 (ec99905_2041_1_1624 e)

private theorem ec99905_2041_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 379)) ec99905_2041_1_993) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1324 e ec99905_2041_1_993 Bool.false (nat_lit 379) (ec99905_2041_1_1629 e ec_h0)

private theorem ec99905_2041_1_1640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_778 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1408 e (ec99905_2041_1_1487 e)

private theorem ec99905_2041_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_534 e) (ec99905_2041_1_548 e)) (Nat.add ec99905_2041_1_785 ec99905_2041_1_812) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1485 e (ec99905_2041_1_1415 e)

private theorem ec99905_2041_1_1642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_778 ec99905_2041_1_685) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1640 e (ec99905_2041_1_1233 e)

private theorem ec99905_2041_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_690 e) (ec99905_2041_1_623 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1092 ec99905_2041_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1516 e (ec99905_2041_1_1345 e ec99905_2041_1_511 (ec99905_2041_1_690 e) (ec99905_2041_1_1294 e) (ec99905_2041_1_1403 e))

private theorem ec99905_2041_1_1644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1092 ec99905_2041_1_813) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1643 e (ec99905_2041_1_1156 e ec_h0)

private theorem ec99905_2041_1_1645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1104 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1006 ec99905_2041_1_1104) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1006 ec99905_2041_1_1104 Bool.false Bool.false (ec99905_2041_1_1639 e ec_h0)

private theorem ec99905_2041_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_977) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_977 Bool.false (nat_lit 19) (ec99905_2041_1_1642 e)

private theorem ec99905_2041_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_726 ec99905_2041_1_748) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1479 e (ec99905_2041_1_1445 e)

private theorem ec99905_2041_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_726 ec99905_2041_1_748) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1647 e (ec99905_2041_1_592 e)

private theorem ec99905_2041_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_766) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1521 e (ec99905_2041_1_1410 e)

private theorem ec99905_2041_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1163) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1163 Bool.false (nat_lit 25599) (ec99905_2041_1_1644 e ec_h0)

private theorem ec99905_2041_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_718 ec99905_2041_1_766) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1649 e (ec99905_2041_1_1254 e)

private theorem ec99905_2041_1_1654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_969 Bool.false (nat_lit 19) (ec99905_2041_1_1648 e)

private theorem ec99905_2041_1_1655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_262 e) (ec99905_2041_1_692 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_695 ec99905_2041_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1620 e (ec99905_2041_1_1364 e ec99905_2041_1_598 (ec99905_2041_1_692 e) (ec99905_2041_1_1329 e) (ec99905_2041_1_1390 e))

private theorem ec99905_2041_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_978) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_978 Bool.false (nat_lit 19) (ec99905_2041_1_1652 e)

private theorem ec99905_2041_1_1657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1063 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1164 ec99905_2041_1_1063) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1164 ec99905_2041_1_1063 Bool.false Bool.true (ec99905_2041_1_1650 e ec_h0)

private theorem ec99905_2041_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_772 ec99905_2041_1_796) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1515 e (ec99905_2041_1_1437 e)

private theorem ec99905_2041_1_1659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_989 ec99905_2041_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_989 ec99905_2041_1_1147 Bool.false Bool.false (ec99905_2041_1_1654 e)

private theorem ec99905_2041_1_1660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_710 ec99905_2041_1_855) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1611 e (ec99905_2041_1_1364 e ec99905_2041_1_570 (ec99905_2041_1_545 e) (ec99905_2041_1_1307 e) (ec99905_2041_1_1394 e))

private theorem ec99905_2041_1_1661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_576 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_708 ec99905_2041_1_830) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1583 e (ec99905_2041_1_1345 e ec99905_2041_1_529 (ec99905_2041_1_576 e) (ec99905_2041_1_1302 e) (ec99905_2041_1_1400 e))

private theorem ec99905_2041_1_1662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_708 ec99905_2041_1_830) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1661 e (ec99905_2041_1_493 e)

private theorem ec99905_2041_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_917 e) (ec99905_2041_1_494 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_797 ec99905_2041_1_736) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1439 e (ec99905_2041_1_1527 e)

private theorem ec99905_2041_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1312 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_712 e) ec99905_2041_1_541) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1478 e (ec99905_2041_1_1491 e)

private theorem ec99905_2041_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_997 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_995 ec99905_2041_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_995 ec99905_2041_1_997 Bool.false Bool.false (ec99905_2041_1_1656 e)

private theorem ec99905_2041_1_1666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1027) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1027 Bool.false (nat_lit 25599) (ec99905_2041_1_1662 e)

private theorem ec99905_2041_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1014 ec99905_2041_1_837) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1625 e (ec99905_2041_1_1314 e ec99905_2041_1_542 (ec99905_2041_1_692 e) (ec99905_2041_1_1276 e) (ec99905_2041_1_1395 e))

private theorem ec99905_2041_1_1668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_838 ec99905_2041_1_664) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1374 e (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) ec99905_2041_1_838 ec99905_2041_1_664 (ec99905_2041_1_1365 e ec99905_2041_1_549 (ec99905_2041_1_589 e) (ec99905_2041_1_1301 e) (ec99905_2041_1_1398 e)) (ec99905_2041_1_1597 e)

private theorem ec99905_2041_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_838 ec99905_2041_1_664) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1668 e (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1342 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_917 e) ec99905_2041_1_537) (Nat.add ec99905_2041_1_801 ec99905_2041_1_734) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1440 e (ec99905_2041_1_1563 e)

private theorem ec99905_2041_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1014 ec99905_2041_1_837) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1667 e (ec99905_2041_1_1361 e)

private theorem ec99905_2041_1_1672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 1572863)) ec99905_2041_1_1018) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1018 Bool.false (nat_lit 1572863) (ec99905_2041_1_1669 e ec_h0)

private theorem ec99905_2041_1_1673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_880 ec99905_2041_1_1060) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1369 e (ec99905_2041_1_692 e) (ec99905_2041_1_784 e) ec99905_2041_1_880 ec99905_2041_1_1060 (ec99905_2041_1_1365 e ec99905_2041_1_598 (ec99905_2041_1_692 e) (ec99905_2041_1_1329 e) (ec99905_2041_1_1390 e)) (ec99905_2041_1_1641 e)

private theorem ec99905_2041_1_1674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_589 e) (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_757 ec99905_2041_1_752) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1511 e (ec99905_2041_1_1508 e)

private theorem ec99905_2041_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_757 ec99905_2041_1_752) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1674 e (ec99905_2041_1_566 e)

private theorem ec99905_2041_1_1676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_2041_1_690 e)) (ec99905_2041_1_638 ec99905_2041_1_580) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28039050992038518462160) ec99905_2041_1_626 (Nat.add (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Nat.mul (Nat.succ n) (Nat.add (ec99905_2041_1_638 ec99905_2041_1_580) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) Bool.true → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739) (ec99905_2041_1_638 ec99905_2041_1_580) (ec99905_2041_1_1664 e)

private theorem ec99905_2041_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_540 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_652 ec99905_2041_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1610 e (ec99905_2041_1_1364 e ec99905_2041_1_527 (ec99905_2041_1_540 e) (ec99905_2041_1_1295 e) (ec99905_2041_1_1401 e))

private theorem ec99905_2041_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1146) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1146 Bool.false (nat_lit 19) (ec99905_2041_1_1671 e)

private theorem ec99905_2041_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_538 ec99905_2041_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_735 ec99905_2041_1_693) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1507 e (ec99905_2041_1_1519 e)

private theorem ec99905_2041_1_1680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_735 ec99905_2041_1_693) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1679 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_2041_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_652 ec99905_2041_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1677 e (ec99905_2041_1_1233 e)

private theorem ec99905_2041_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_880 ec99905_2041_1_1060) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1673 e (ec99905_2041_1_1361 e)

private theorem ec99905_2041_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 230399)) ec99905_2041_1_994) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_994 Bool.false (nat_lit 230399) (ec99905_2041_1_1675 e)

private theorem ec99905_2041_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1070 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_936 ec99905_2041_1_1070) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_936 ec99905_2041_1_1070 Bool.true Bool.false (ec99905_2041_1_1680 e)

private theorem ec99905_2041_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1001) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1001 Bool.false (nat_lit 786431) (ec99905_2041_1_1681 e)

private theorem ec99905_2041_1_1686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1035 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1007 ec99905_2041_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1007 ec99905_2041_1_1035 Bool.false Bool.false (ec99905_2041_1_1683 e)

private theorem ec99905_2041_1_1687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1158) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1158 Bool.false (nat_lit 786431) (ec99905_2041_1_1682 e)

private theorem ec99905_2041_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1022 ec99905_2041_1_1032) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1022 ec99905_2041_1_1032 Bool.false Bool.false (ec99905_2041_1_1685 e)

private theorem ec99905_2041_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_548 e) (ec99905_2041_1_263 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_819 ec99905_2041_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1428 e (ec99905_2041_1_1609 e)

private theorem ec99905_2041_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_712 e) (ec99905_2041_1_691 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_760 ec99905_2041_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1540 e (ec99905_2041_1_1541 e)

private theorem ec99905_2041_1_1691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_760 ec99905_2041_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1690 e (ec99905_2041_1_592 e)

private theorem ec99905_2041_1_1692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_819 ec99905_2041_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1689 e (ec99905_2041_1_1254 e)

private theorem ec99905_2041_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_589 e) (ec99905_2041_1_138 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_743 ec99905_2041_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1529 e (ec99905_2041_1_1557 e)

private theorem ec99905_2041_1_1694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_743 ec99905_2041_1_696) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1693 e (ec99905_2041_1_882 e ec_h0)

private theorem ec99905_2041_1_1695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_990) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_990 Bool.false (nat_lit 786431) (ec99905_2041_1_1691 e)

private theorem ec99905_2041_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1000) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1000 Bool.false (nat_lit 786431) (ec99905_2041_1_1692 e)

private theorem ec99905_2041_1_1697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_156 (ec99905_2041_1_545 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_687 ec99905_2041_1_759) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1596 e (ec99905_2041_1_1484 e)

private theorem ec99905_2041_1_1698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_1133 e) (ec99905_2041_1_1096 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_767 ec99905_2041_1_1067) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1496 e (ec99905_2041_1_1593 e)

private theorem ec99905_2041_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1094 ec99905_2041_1_1062) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1501 e (ec99905_2041_1_1592 e)

private theorem ec99905_2041_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 230399)) ec99905_2041_1_941) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1352 e ec99905_2041_1_941 Bool.false (nat_lit 230399) (ec99905_2041_1_1694 e ec_h0)

private theorem ec99905_2041_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_751 ec99905_2041_1_1030) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1460 e (ec99905_2041_1_1614 e)

private theorem ec99905_2041_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28039050992038518462160) ec99905_2041_1_626 (Nat.add (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Nat.mul (Nat.succ n) (Nat.add (ec99905_2041_1_638 ec99905_2041_1_580) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) Bool.true → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1676 e (ec99905_2041_1_1313 e ec99905_2041_1_580 (ec99905_2041_1_690 e) (ec99905_2041_1_1287 e) (ec99905_2041_1_1392 e))

private theorem ec99905_2041_1_1703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 28039050992038518462160) ec99905_2041_1_626 (Nat.add (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Nat.mul (Nat.succ (nat_lit 19)) (Nat.add (ec99905_2041_1_638 ec99905_2041_1_580) (Nat.add ec99905_2041_1_725 ec99905_2041_1_739))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) Bool.true → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1702 e (nat_lit 19)

private theorem ec99905_2041_1_1704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28039050992038518462160) ec99905_2041_1_626 (ec99905_2041_1_1308 e)) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) Bool.true → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1703 e ((by decide +kernel))

private theorem ec99905_2041_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_2041_1_715 e) (ec99905_2041_1_654 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_731 ec99905_2041_1_773) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1601 e (ec99905_2041_1_1494 e)

private theorem ec99905_2041_1_1706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_695 ec99905_2041_1_877) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1655 e (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec99905_2041_1_138 e) ec99905_2041_1_148 (ec99905_2041_1_517 e) (ec99905_2041_1_262 e) (ec99905_2041_1_692 e) (ec99905_2041_1_182 e (nat_lit 11) ec99905_2041_1_88 (ec99905_2041_1_138 e) (ec99905_2041_1_1161 e)) (ec99905_2041_1_1309 e) (ec99905_2041_1_1255 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 56) ec99905_2041_1_194 (ec99905_2041_1_919 e) (Nat.add ec99905_2041_1_620 ec99905_2041_1_939) ec99905_2041_1_148 (ec99905_2041_1_517 e) (Nat.mul (nat_lit 11) ec99905_2041_1_280) (ec99905_2041_1_260 ec99905_2041_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_948 e) ec99905_2041_1_88 ec99905_2041_1_280 (nat_lit 11) (ec99905_2041_1_945 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec99905_2041_1_1283 e))) (ec99905_2041_1_946 e ec99905_2041_1_68 (ec99905_2041_1_517 e) ec99905_2041_1_565 (ec99905_2041_1_1197 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_2041_1_951 e ec99905_2041_1_620 ec99905_2041_1_939 Bool.false Bool.false (ec99905_2041_1_963 e ec99905_2041_1_88 (ec99905_2041_1_154 e) ec99905_2041_1_338 ec99905_2041_1_474 (ec99905_2041_1_1298 e) (ec99905_2041_1_945 e ec99905_2041_1_120 (ec99905_2041_1_154 e) (ec99905_2041_1_816 e) (ec99905_2041_1_947 e)) (ec99905_2041_1_191 (ec99905_2041_1_738 e) (Nat.add ec99905_2041_1_418 ec99905_2041_1_694) ec99905_2041_1_88 (ec99905_2041_1_154 e) ec99905_2041_1_243 ec99905_2041_1_377 (ec99905_2041_1_792 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2041_1_1189 e)) (ec99905_2041_1_795 e ec99905_2041_1_50 (ec99905_2041_1_154 e) ec99905_2041_1_561 (ec99905_2041_1_787 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_794 e) ec99905_2041_1_418 ec99905_2041_1_694 Bool.false Bool.false (ec99905_2041_1_802 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_152 (nat_lit 0) ec99905_2041_1_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_794 e)) (ec99905_2041_1_792 e ec99905_2041_1_18 ec99905_2041_1_152 ec99905_2041_1_321 (ec99905_2041_1_1132 e)) ec99905_2041_1_662) (ec99905_2041_1_802 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_2041_1_152 ec99905_2041_1_88) (ec99905_2041_1_154 e) ec99905_2041_1_522 ec99905_2041_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_794 e) ec99905_2041_1_152 ec99905_2041_1_88 ec99905_2041_1_341 ec99905_2041_1_234 (ec99905_2041_1_795 e ec99905_2041_1_18 ec99905_2041_1_152 ec99905_2041_1_321 (ec99905_2041_1_1132 e)) (ec99905_2041_1_795 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2041_1_1189 e))) (ec99905_2041_1_792 e ec99905_2041_1_50 (ec99905_2041_1_154 e) ec99905_2041_1_561 (ec99905_2041_1_787 e)) (ec99905_2041_1_457 e ec_h0).2)))) (ec99905_2041_1_951 e ec99905_2041_1_597 ec99905_2041_1_780 Bool.false Bool.false (ec99905_2041_1_963 e ec99905_2041_1_166 ec99905_2041_1_155 ec99905_2041_1_408 ec99905_2041_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_948 e) ec99905_2041_1_88 ec99905_2041_1_338 (nat_lit 10) (ec99905_2041_1_1298 e)) (ec99905_2041_1_945 e ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284 (ec99905_2041_1_1268 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_2041_1_155 ec99905_2041_1_166 ec99905_2041_1_554)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_2041_1_948 e) (ec99905_2041_1_463 e) (ec99905_2041_1_517 e) ec99905_2041_1_624 ec99905_2041_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_2041_1_948 e) (ec99905_2041_1_154 e) ec99905_2041_1_155 ec99905_2041_1_486 ec99905_2041_1_420 (ec99905_2041_1_946 e ec99905_2041_1_120 (ec99905_2041_1_154 e) (ec99905_2041_1_816 e) (ec99905_2041_1_947 e)) (ec99905_2041_1_946 e ec99905_2041_1_7 ec99905_2041_1_155 ec99905_2041_1_284 (ec99905_2041_1_1268 e))) (ec99905_2041_1_945 e ec99905_2041_1_68 (ec99905_2041_1_517 e) ec99905_2041_1_565 (ec99905_2041_1_1197 e)) (ec99905_2041_1_339 e))))))

private theorem ec99905_2041_1_1707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1004 ec99905_2041_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1004 ec99905_2041_1_1162 Bool.false Bool.false (ec99905_2041_1_1695 e)

private theorem ec99905_2041_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1137 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_953 ec99905_2041_1_1137) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1354 e ec99905_2041_1_953 ec99905_2041_1_1137 Bool.false Bool.false (ec99905_2041_1_1700 e ec_h0)

private theorem ec99905_2041_1_1709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_751 ec99905_2041_1_1030) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1701 e (ec99905_2041_1_1376 e)

private theorem ec99905_2041_1_1710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_681 ec99905_2041_1_815) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1632 e (ec99905_2041_1_1430 e ec_h0)

private theorem ec99905_2041_1_1711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1192 ec99905_2041_1_1202) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1192 ec99905_2041_1_1202 Bool.false Bool.false (ec99905_2041_1_1699 e)

private theorem ec99905_2041_1_1712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1006 ec99905_2041_1_1104) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1645 e ec_h0 (ec99905_2041_1_1409 e ec_h0)

private theorem ec99905_2041_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1037) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1037 Bool.false (nat_lit 786431) (ec99905_2041_1_1706 e ec_h0)

private theorem ec99905_2041_1_1714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1324 e ec99905_2041_1_1131 Bool.false (nat_lit 19) (ec99905_2041_1_1709 e)

private theorem ec99905_2041_1_1715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.mul (Nat.succ (nat_lit 379)) ec99905_2041_1_999) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1324 e ec99905_2041_1_999 Bool.true (nat_lit 379) (ec99905_2041_1_1710 e ec_h0)

private theorem ec99905_2041_1_1716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1190 ec99905_2041_1_1238) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1190 ec99905_2041_1_1238 Bool.false Bool.true (ec99905_2041_1_1712 e ec_h0)

private theorem ec99905_2041_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_992 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1057 ec99905_2041_1_992) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1057 ec99905_2041_1_992 Bool.false Bool.true (ec99905_2041_1_1713 e ec_h0)

private theorem ec99905_2041_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) (ec99905_2041_1_907 e)) (Nat.add ec99905_2041_1_709 ec99905_2041_1_737) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1589 e (ec99905_2041_1_1559 e)

private theorem ec99905_2041_1_1719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1136 ec99905_2041_1_1165) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1136 ec99905_2041_1_1165 Bool.false Bool.false (ec99905_2041_1_1714 e)

private theorem ec99905_2041_1_1720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_2041_1_538 ec99905_2041_1_170 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_741 ec99905_2041_1_679) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1573 e (ec99905_2041_1_1581 e)

private theorem ec99905_2041_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_741 ec99905_2041_1_679) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1720 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_2041_1_1722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 1106)) ec99905_2041_1_935) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1352 e ec99905_2041_1_935 Bool.true (nat_lit 1106) (ec99905_2041_1_1721 e)

private theorem ec99905_2041_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_710 ec99905_2041_1_855) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1660 e (ec99905_2041_1_1430 e ec_h0)

private theorem ec99905_2041_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_742 ec99905_2041_1_1101) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1626 e (ec99905_2041_1_1517 e)

private theorem ec99905_2041_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_691 e) (ec99905_2041_1_775 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1065 ec99905_2041_1_758) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1638 e (ec99905_2041_1_1514 e)

private theorem ec99905_2041_1_1726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 1572863)) ec99905_2041_1_1036) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1036 Bool.true (nat_lit 1572863) (ec99905_2041_1_1723 e ec_h0)

private theorem ec99905_2041_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_2041_1_1363 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_676 e) ec99905_2041_1_161) (Nat.add ec99905_2041_1_709 ec99905_2041_1_711) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1588 e (ec99905_2041_1_1599 e)

private theorem ec99905_2041_1_1728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1172 ec99905_2041_1_1061) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1564 e (ec99905_2041_1_1619 e)

private theorem ec99905_2041_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1065 ec99905_2041_1_758) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1725 e (ec99905_2041_1_1376 e)

private theorem ec99905_2041_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_494 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_2041_1_138 e) (ec99905_2041_1_63 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_727 ec99905_2041_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1548 e (ec99905_2041_1_1630 e)

private theorem ec99905_2041_1_1731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_727 ec99905_2041_1_1033) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1730 e ((ec99905_2041_1_273 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_2041_1_273 e).1 (ec99905_2041_1_883 e ec_h0) (ec99905_2041_1_460 e ec_h0)))

private theorem ec99905_2041_1_1732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_2041_1_1077 e) (ec99905_2041_1_697 e (ec99905_2041_1_907 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_886 ec99905_2041_1_940) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1369 e (ec99905_2041_1_1077 e) (ec99905_2041_1_697 e (ec99905_2041_1_907 e)) ec99905_2041_1_886 ec99905_2041_1_940 (ec99905_2041_1_1365 e ec99905_2041_1_619 (ec99905_2041_1_1077 e) (ec99905_2041_1_1335 e) (ec99905_2041_1_1362 e)) (ec99905_2041_1_1718 e)

private theorem ec99905_2041_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_886 ec99905_2041_1_940) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1732 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_2041_1_676 e) (ec99905_2041_1_900 e))

private theorem ec99905_2041_1_1734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_2041_1_1130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1352 e ec99905_2041_1_1130 Bool.false (nat_lit 25599) (ec99905_2041_1_1731 e ec_h0)

private theorem ec99905_2041_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 786431)) ec99905_2041_1_1145) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1145 Bool.false (nat_lit 786431) (ec99905_2041_1_1729 e)

private theorem ec99905_2041_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_2041_1_1139) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1139 Bool.false (nat_lit 19) (ec99905_2041_1_1733 e)

private theorem ec99905_2041_1_1737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_2041_1_1079 e) (ec99905_2041_1_1029 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_779 ec99905_2041_1_1015) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1471 e (ec99905_2041_1_1670 e)

private theorem ec99905_2041_1_1738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1148 ec99905_2041_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1148 ec99905_2041_1_1023 Bool.false Bool.false (ec99905_2041_1_1735 e)

private theorem ec99905_2041_1_1739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_687 ec99905_2041_1_759) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1697 e (ec99905_2041_1_1430 e ec_h0)

private theorem ec99905_2041_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.mul (Nat.succ (nat_lit 230399)) ec99905_2041_1_944) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1352 e ec99905_2041_1_944 Bool.true (nat_lit 230399) (ec99905_2041_1_1739 e ec_h0)

private theorem ec99905_2041_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_936 ec99905_2041_1_1070) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1684 e (ec99905_2041_1_1565 e)

private theorem ec99905_2041_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1173 ec99905_2041_1_1020) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1472 e ec_h0 (ec99905_2041_1_1715 e ec_h0)

private theorem ec99905_2041_1_1749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_995 ec99905_2041_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1665 e (ec99905_2041_1_1646 e)

private theorem ec99905_2041_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_989 ec99905_2041_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1659 e (ec99905_2041_1_1678 e)

private theorem ec99905_2041_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_2041_1_712 e)) (ec99905_2041_1_697 e ec99905_2041_1_161) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_754 ec99905_2041_1_934) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1578 e (ec99905_2041_1_1727 e)

private theorem ec99905_2041_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_754 ec99905_2041_1_934) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1757 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_2041_1_676 e)).2.1 ((ec99905_2041_1_586 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_2041_1_22 e)).1))

private theorem ec99905_2041_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.mul (Nat.succ (nat_lit 11)) ec99905_2041_1_1105) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1367 e ec99905_2041_1_1105 Bool.true (nat_lit 11) (ec99905_2041_1_1758 e)

private theorem ec99905_2041_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_721 ec99905_2041_1_943) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1616 e (ec99905_2041_1_1722 e)

private theorem ec99905_2041_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1007 ec99905_2041_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1686 e (ec99905_2041_1_1666 e)

private theorem ec99905_2041_1_1763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1095 ec99905_2041_1_1142) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1571 e (ec99905_2041_1_1736 e)

private theorem ec99905_2041_1_1764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1059 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1107 ec99905_2041_1_1059) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1107 ec99905_2041_1_1059 Bool.true Bool.true (ec99905_2041_1_1760 e)

private theorem ec99905_2041_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1175 ec99905_2041_1_1241) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1175 ec99905_2041_1_1241 Bool.false Bool.false (ec99905_2041_1_1762 e)

private theorem ec99905_2041_1_1766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1229 ec99905_2041_1_1220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1229 ec99905_2041_1_1220 Bool.false Bool.false (ec99905_2041_1_1763 e)

private theorem ec99905_2041_1_1767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1022 ec99905_2041_1_1032) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1688 e (ec99905_2041_1_1672 e ec_h0)

private theorem ec99905_2041_1_1768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_724 ec99905_2041_1_1171) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1566 e (ec99905_2041_1_1743 e)

private theorem ec99905_2041_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1004 ec99905_2041_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1707 e (ec99905_2041_1_1687 e)

private theorem ec99905_2041_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1282 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1195 ec99905_2041_1_1282) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1195 ec99905_2041_1_1282 Bool.true Bool.false (ec99905_2041_1_1768 e)

private theorem ec99905_2041_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1148 ec99905_2041_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1738 e (ec99905_2041_1_1696 e)

private theorem ec99905_2041_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_953 ec99905_2041_1_1137) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1708 e ec_h0 (ec99905_2041_1_1734 e ec_h0)

private theorem ec99905_2041_1_1775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1174 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1210 ec99905_2041_1_1174) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1210 ec99905_2041_1_1174 Bool.false Bool.false (ec99905_2041_1_1772 e)

private theorem ec99905_2041_1_1776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1236 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1193 ec99905_2041_1_1236) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1193 ec99905_2041_1_1236 Bool.false Bool.true (ec99905_2041_1_1773 e ec_h0)

private theorem ec99905_2041_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1076 ec99905_2041_1_1102) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1628 e (ec99905_2041_1_1761 e)

private theorem ec99905_2041_1_1780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1286 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1198 ec99905_2041_1_1286) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1198 ec99905_2041_1_1286 Bool.true Bool.false (ec99905_2041_1_1779 e)

private theorem ec99905_2041_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1190 ec99905_2041_1_1238) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1716 e ec_h0 (ec99905_2041_1_1744 e ec_h0)

private theorem ec99905_2041_1_1782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1136 ec99905_2041_1_1165) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1719 e (ec99905_2041_1_1749 e)

private theorem ec99905_2041_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1290 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1261 ec99905_2041_1_1290) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1261 ec99905_2041_1_1290 Bool.false Bool.true (ec99905_2041_1_1782 e)

private theorem ec99905_2041_1_1784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1192 ec99905_2041_1_1202) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1711 e (ec99905_2041_1_1756 e)

private theorem ec99905_2041_1_1785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1107 ec99905_2041_1_1059) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1764 e (ec99905_2041_1_1726 e ec_h0)

private theorem ec99905_2041_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1175 ec99905_2041_1_1241) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1765 e (ec99905_2041_1_1728 e)

private theorem ec99905_2041_1_1787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1177 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1196 ec99905_2041_1_1177) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1196 ec99905_2041_1_1177 Bool.true Bool.true (ec99905_2041_1_1785 e ec_h0)

private theorem ec99905_2041_1_1788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1229 ec99905_2041_1_1220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1766 e (ec99905_2041_1_1769 e)

private theorem ec99905_2041_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1210 ec99905_2041_1_1174) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1775 e (ec99905_2041_1_1767 e ec_h0)

private theorem ec99905_2041_1_1790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) ec99905_2041_1_1275 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1277 ec99905_2041_1_1275) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1375 e ec99905_2041_1_1277 ec99905_2041_1_1275 Bool.false Bool.true (ec99905_2041_1_1789 e ec_h0)

private theorem ec99905_2041_1_1791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1195 ec99905_2041_1_1282) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1770 e (ec99905_2041_1_1784 e)

private theorem ec99905_2041_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) ec99905_2041_1_1355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1318 e ec99905_2041_1_1330 ec99905_2041_1_1355 Bool.true Bool.true (ec99905_2041_1_1791 e)

private theorem ec99905_2041_1_1793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1261 ec99905_2041_1_1290) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1783 e (ec99905_2041_1_1781 e ec_h0)

private theorem ec99905_2041_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1198 ec99905_2041_1_1286) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1780 e (ec99905_2041_1_1786 e)

private theorem ec99905_2041_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) ec99905_2041_1_1379 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1342 e) (Nat.add ec99905_2041_1_1332 ec99905_2041_1_1379) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_2041_1_1354 e ec99905_2041_1_1332 ec99905_2041_1_1379 Bool.true Bool.true (ec99905_2041_1_1794 e)

private theorem ec99905_2041_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1312 e) (Nat.add ec99905_2041_1_1330 ec99905_2041_1_1355) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1792 e (ec99905_2041_1_1793 e ec_h0)

private theorem ec99905_2041_1_1797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_2041_1_891 e) (ec99905_2041_1_690 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1704 e (ec99905_2041_1_1796 e ec_h0)

private theorem ec99905_2041_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_654 e) (ec99905_2041_1_715 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_654 e) (ec99905_2041_1_715 e)) (ec99905_2041_1_690 e) (ec99905_2041_1_891 e) (ec99905_2041_1_76 (nat_lit 5) (ec99905_2041_1_654 e) (ec99905_2041_1_676 e) (ec99905_2041_1_1108 e ec_h0)) (ec99905_2041_1_1797 e ec_h0)

private theorem ec99905_2041_1_1799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_2041_1_715 e) (ec99905_2041_1_654 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_2041_1_654 e) (ec99905_2041_1_715 e) (ec99905_2041_1_1798 e ec_h0)

private theorem ec99905_2041_1_1800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_731 ec99905_2041_1_773) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1705 e (ec99905_2041_1_1799 e ec_h0)

private theorem ec99905_2041_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1057 ec99905_2041_1_992) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1717 e ec_h0 (ec99905_2041_1_1800 e ec_h0)

private theorem ec99905_2041_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1196 ec99905_2041_1_1177) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1787 e ec_h0 (ec99905_2041_1_1801 e ec_h0)

private theorem ec99905_2041_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_2041_1_1363 e) (Nat.add ec99905_2041_1_1277 ec99905_2041_1_1275) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_2041_1_1790 e ec_h0 (ec99905_2041_1_1802 e ec_h0)

private theorem ec99905_2041_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LT.lt Real Real.instLT (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e) h

private theorem ec99905_2041_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_654 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1129 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) (ec99905_2041_1_1804 e h) (ec99905_2041_1_1108 e ec_h0)

private theorem ec99905_2041_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1077 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 44) ec99905_2041_1_53 (ec99905_2041_1_1219 e) (Nat.add ec99905_2041_1_275 ec99905_2041_1_502) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1077 e) (nat_lit 0) (ec99905_2041_1_99 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_2041_1_1228 e)) (ec99905_2041_1_1225 e (nat_lit 1) (ec99905_2041_1_1077 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_2041_1_1338 e)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1228 e) ec99905_2041_1_275 ec99905_2041_1_502 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_2041_1_1228 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_1129 e) (nat_lit 0) ec99905_2041_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_1228 e)) (ec99905_2041_1_1226 e ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_654 e) (ec99905_2041_1_1129 e) ((ec99905_2041_1_621 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_2041_1_93 e) ec99905_2041_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_13 e) (ec99905_2041_1_460 e ec_h0))) (ec99905_2041_1_1804 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_2041_1_1228 e) (ec99905_2041_1_1129 e) (ec99905_2041_1_1082 e) ec99905_2041_1_229 ec99905_2041_1_202 (ec99905_2041_1_1225 e ec99905_2041_1_35 (ec99905_2041_1_1129 e) (ec99905_2041_1_1093 e) (ec99905_2041_1_1227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1228 e) (ec99905_2041_1_1077 e) ec99905_2041_1_100 (nat_lit 10) (ec99905_2041_1_1226 e (nat_lit 1) (ec99905_2041_1_1077 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_2041_1_1338 e))) (ec99905_2041_1_1272 e)))

private theorem ec99905_2041_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1129 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_2041_1_1077 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_2041_1_1129 e) (ec99905_2041_1_1077 e) Bool.false (nat_lit 10) (nat_lit 1) (ec99905_2041_1_1128 e) ((by decide +kernel))).1 (ec99905_2041_1_1806 e ec_h0 h)

private theorem ec99905_2041_1_1808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_2041_1_1077 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_2041_1_907 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ ec99905_2041_1_76 (nat_lit 1) (ec99905_2041_1_1077 e) (ec99905_2041_1_907 e) (ec99905_2041_1_1806 e ec_h0 h) (ec99905_2041_1_1636 e (ec99905_2041_1_1375 e ec99905_2041_1_1339 ec99905_2041_1_1356 Bool.true Bool.true (ec99905_2041_1_1375 e ec99905_2041_1_1224 ec99905_2041_1_1293 Bool.true Bool.false (ec99905_2041_1_1375 e ec99905_2041_1_1039 ec99905_2041_1_1157 Bool.true Bool.true (ec99905_2041_1_1658 e (ec99905_2041_1_1804 e h)) (ec99905_2041_1_1724 e)) (ec99905_2041_1_1788 e)) (ec99905_2041_1_1803 e ec_h0)))

private theorem ec99905_2041_1_1809_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 17000519338330722773639600) ec99905_2041_1_636 (ec99905_2041_1_1337 e) (Nat.add ec99905_2041_1_1332 ec99905_2041_1_1379) (ec99905_2041_1_1795 e (ec99905_2041_1_1354 e ec99905_2041_1_1291 ec99905_2041_1_1288 Bool.true Bool.true (ec99905_2041_1_1776 e ec_h0 (ec99905_2041_1_1657 e ec_h0 (ec99905_2041_1_1352 e ec99905_2041_1_1047 Bool.true (nat_lit 25599) (ec99905_2041_1_1631 e (ec99905_2041_1_1805 e ec_h0 h))))) (ec99905_2041_1_1354 e ec99905_2041_1_1205 ec99905_2041_1_1204 Bool.true Bool.false (ec99905_2041_1_1354 e ec99905_2041_1_1154 ec99905_2041_1_973 Bool.false Bool.true (ec99905_2041_1_1352 e ec99905_2041_1_1149 Bool.false (nat_lit 25599) (ec99905_2041_1_1698 e (ec99905_2041_1_1807 e ec_h0 h))) (ec99905_2041_1_1741 e ec_h0)) (ec99905_2041_1_1354 e ec99905_2041_1_1140 ec99905_2041_1_1031 Bool.false Bool.false (ec99905_2041_1_1352 e ec99905_2041_1_1138 Bool.false (nat_lit 25599) (ec99905_2041_1_1737 e (ec99905_2041_1_1808 e ec_h0 h))) (ec99905_2041_1_1352 e ec99905_2041_1_1011 Bool.false (nat_lit 25599) (ec99905_2041_1_1663 e (ec99905_2041_1_76 (nat_lit 0) (ec99905_2041_1_907 e) (ec99905_2041_1_456 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_2041_1_907 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_907 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_2041_1_917 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_2041_1_907 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_907 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec99905_2041_1_917 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_2041_1_907 e)).1 (ec99905_2041_1_261 (ec99905_2041_1_907 e) ec99905_2041_1_352 (ec99905_2041_1_158 (ec99905_2041_1_898 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_2041_1_881 e)).2 (ec99905_2041_1_1166 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 18889465931478601255774876) ec99905_2041_1_48 (ec99905_2041_1_981 e) (Nat.add ec99905_2041_1_528 ec99905_2041_1_353) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_2041_1_917 e) (nat_lit 0) (ec99905_2041_1_94 ec99905_2041_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_2041_1_1026 e)) (ec99905_2041_1_1025 e ec99905_2041_1_12 (ec99905_2041_1_917 e) ec99905_2041_1_325 (ec99905_2041_1_1021 e)) (nat_lit 12799) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1026 e) ec99905_2041_1_528 ec99905_2041_1_353 Bool.true Bool.true (ec99905_2041_1_1028 e ec99905_2041_1_171 (ec99905_2041_1_921 e) ec99905_2041_1_196 ec99905_2041_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_2041_1_1026 e) ec99905_2041_1_88 ec99905_2041_1_111 (nat_lit 4722366482869650313930919) (ec99905_2041_1_1025 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18889465931478601255774876)) (ec99905_2041_1_1232 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_2041_1_1026 e) (ec99905_2041_1_917 e) ec99905_2041_1_180 (nat_lit 12800) (ec99905_2041_1_1024 e ec99905_2041_1_12 (ec99905_2041_1_917 e) ec99905_2041_1_325 (ec99905_2041_1_1021 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 188894659314786012559131160) ec99905_2041_1_213 (ec99905_2041_1_1199 e) (Nat.add ec99905_2041_1_640 ec99905_2041_1_998) ec99905_2041_1_171 (ec99905_2041_1_921 e) (Nat.mul (nat_lit 4722366482869650313930919) ec99905_2041_1_344) (Nat.mul (nat_lit 12800) ec99905_2041_1_488) (ec99905_2041_1_1230 e (nat_lit 4722366482869650313930919) (ec99905_2041_1_1384 e)) (ec99905_2041_1_1216 e (ec99905_2041_1_917 e) ec99905_2041_1_488 (nat_lit 12800) (ec99905_2041_1_1211 e ec99905_2041_1_101 (ec99905_2041_1_917 e) (ec99905_2041_1_1152 e) (ec99905_2041_1_1213 e))) (nat_lit 9) ((by decide +kernel)) (ec99905_2041_1_1214 e ec99905_2041_1_640 ec99905_2041_1_998 Bool.true Bool.true (ec99905_2041_1_1217 e ec99905_2041_1_615 Bool.true (nat_lit 12799) (ec99905_2041_1_1215 e ec99905_2041_1_535 ec99905_2041_1_149 ec99905_2041_1_440 ec99905_2041_1_370 (ec99905_2041_1_1216 e ec99905_2041_1_530 ec99905_2041_1_369 (nat_lit 10) (ec99905_2041_1_1211 e ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306 (ec99905_2041_1_1381 e))) (ec99905_2041_1_1230 e (nat_lit 7) (ec99905_2041_1_1384 e)) ec99905_2041_1_1380)) (ec99905_2041_1_1214 e ec99905_2041_1_675 ec99905_2041_1_823 Bool.true Bool.false (ec99905_2041_1_1217 e ec99905_2041_1_637 Bool.true (nat_lit 9) (ec99905_2041_1_1215 e ec99905_2041_1_142 (ec99905_2041_1_1091 e) ec99905_2041_1_410 ec99905_2041_1_489 (ec99905_2041_1_1216 e ec99905_2041_1_88 ec99905_2041_1_298 (nat_lit 4722366482869650313939879) (ec99905_2041_1_1211 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 188894659314786012559131160)) (ec99905_2041_1_1382 e))) (ec99905_2041_1_1218 e (ec99905_2041_1_1079 e) ec99905_2041_1_425 (nat_lit 12800) (ec99905_2041_1_1209 e ec99905_2041_1_52 (ec99905_2041_1_1079 e) ec99905_2041_1_704 (ec99905_2041_1_1333 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 94447329657393006280161280) ec99905_2041_1_225 (ec99905_2041_1_1239 e) (Nat.add ec99905_2041_1_699 ec99905_2041_1_983) ec99905_2041_1_142 (ec99905_2041_1_1091 e) (Nat.mul (nat_lit 4722366482869650313939879) ec99905_2041_1_274) (Nat.mul (nat_lit 12800) ec99905_2041_1_438) (ec99905_2041_1_1259 e (nat_lit 4722366482869650313939879) (ec99905_2041_1_1387 e)) (ec99905_2041_1_1249 e (ec99905_2041_1_1079 e) ec99905_2041_1_438 (nat_lit 12800) (ec99905_2041_1_1244 e ec99905_2041_1_75 (ec99905_2041_1_1079 e) (ec99905_2041_1_1151 e) (ec99905_2041_1_1358 e))) (nat_lit 4) ((by decide +kernel)) (ec99905_2041_1_1538 e (ec99905_2041_1_1253 e ec99905_2041_1_644 ec99905_2041_1_809 Bool.true Bool.false (ec99905_2041_1_1251 e ec99905_2041_1_614 Bool.true (nat_lit 2559) (ec99905_2041_1_1250 e ec99905_2041_1_145 (ec99905_2041_1_1135 e) ec99905_2041_1_373 ec99905_2041_1_449 (ec99905_2041_1_1249 e ec99905_2041_1_88 ec99905_2041_1_346 (nat_lit 9223372036854785769472) (ec99905_2041_1_1244 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657393006280161280)) (ec99905_2041_1_1385 e))) (ec99905_2041_1_1252 e (ec99905_2041_1_1133 e) ec99905_2041_1_405 (nat_lit 25) (ec99905_2041_1_1245 e ec99905_2041_1_10 (ec99905_2041_1_1133 e) ec99905_2041_1_336 (ec99905_2041_1_1383 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 36893488147419143078088) ec99905_2041_1_128 (ec99905_2041_1_1180 e) (Nat.add ec99905_2041_1_601 ec99905_2041_1_605) ec99905_2041_1_145 (ec99905_2041_1_1135 e) (Nat.mul (nat_lit 9223372036854785769472) ec99905_2041_1_214) (Nat.mul (nat_lit 25) ec99905_2041_1_337) (ec99905_2041_1_1187 e ec99905_2041_1_88 ec99905_2041_1_214 (nat_lit 9223372036854785769472) (ec99905_2041_1_1185 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419143078088)) (ec99905_2041_1_1378 e))) (ec99905_2041_1_1186 e (ec99905_2041_1_1133 e) ec99905_2041_1_337 (nat_lit 25) (ec99905_2041_1_1182 e ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292 (ec99905_2041_1_1305 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_2041_1_1778_s841 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1181 e) ec99905_2041_1_571 Bool.true (nat_lit 24) (ec99905_2041_1_1188 e (ec99905_2041_1_690 e) (ec99905_2041_1_1133 e) ec99905_2041_1_390 ec99905_2041_1_322 (ec99905_2041_1_1182 e ec99905_2041_1_58 (ec99905_2041_1_690 e) (ec99905_2041_1_1150 e) (ec99905_2041_1_1183 e)) (ec99905_2041_1_1185 e ec99905_2041_1_15 (ec99905_2041_1_1133 e) ec99905_2041_1_292 (ec99905_2041_1_1305 e)) (ec99905_2041_1_1805 e ec_h0 h))))))) (ec99905_2041_1_1251 e ec99905_2041_1_783 Bool.false (nat_lit 63999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_2041_1_1247 e) (ec99905_2041_1_1133 e) (ec99905_2041_1_1096 e) ec99905_2041_1_407 ec99905_2041_1_668 (ec99905_2041_1_1244 e ec99905_2041_1_10 (ec99905_2041_1_1133 e) ec99905_2041_1_336 (ec99905_2041_1_1383 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_1247 e) (ec99905_2041_1_1079 e) ec99905_2041_1_42 ec99905_2041_1_424 ec99905_2041_1_491 (ec99905_2041_1_1245 e ec99905_2041_1_75 (ec99905_2041_1_1079 e) (ec99905_2041_1_1151 e) (ec99905_2041_1_1358 e)) (ec99905_2041_1_1245 e ec99905_2041_1_123 ec99905_2041_1_42 (ec99905_2041_1_1235 e) (ec99905_2041_1_1248 e))) (ec99905_2041_1_1807 e ec_h0 h)))))))) (ec99905_2041_1_1217 e ec99905_2041_1_798 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_1212 e) (ec99905_2041_1_1079 e) (ec99905_2041_1_1029 e) ec99905_2041_1_441 ec99905_2041_1_663 (ec99905_2041_1_1211 e ec99905_2041_1_52 (ec99905_2041_1_1079 e) ec99905_2041_1_704 (ec99905_2041_1_1333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_2041_1_1212 e) (ec99905_2041_1_917 e) ec99905_2041_1_537 ec99905_2041_1_479 ec99905_2041_1_445 (ec99905_2041_1_1209 e ec99905_2041_1_101 (ec99905_2041_1_917 e) (ec99905_2041_1_1152 e) (ec99905_2041_1_1213 e)) (ec99905_2041_1_1218 e ec99905_2041_1_530 ec99905_2041_1_411 (nat_lit 1) (ec99905_2041_1_1209 e ec99905_2041_1_21 ec99905_2041_1_530 ec99905_2041_1_306 (ec99905_2041_1_1381 e)))) (ec99905_2041_1_1808 e ec_h0 h))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_2041_1_1026 e) ec99905_2041_1_193 Bool.true (nat_lit 4722366482869650313930918) (ec99905_2041_1_1028 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_2041_1_88 (nat_lit 0) ec99905_2041_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_2041_1_1026 e)) (ec99905_2041_1_1024 e (nat_lit 1) ec99905_2041_1_88 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18889465931478601255774876)) (ec99905_2041_1_1232 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))) (ec99905_2041_1_191 (ec99905_2041_1_1103 e) (Nat.add ec99905_2041_1_572 ec99905_2041_1_524) (ec99905_2041_1_907 e) (ec99905_2041_1_456 e) ec99905_2041_1_243 ec99905_2041_1_377 (ec99905_2041_1_1127 e (nat_lit 1) (ec99905_2041_1_907 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2041_1_1304 e)) (ec99905_2041_1_1123 e ec99905_2041_1_50 (ec99905_2041_1_456 e) (ec99905_2041_1_1034 e) (ec99905_2041_1_1122 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_2041_1_1124 e) ec99905_2041_1_572 ec99905_2041_1_524 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_2041_1_1124 e) (ec99905_2041_1_506 e) (ec99905_2041_1_456 e) ec99905_2041_1_341 ec99905_2041_1_391 (ec99905_2041_1_1123 e ec99905_2041_1_18 (ec99905_2041_1_506 e) (ec99905_2041_1_922 e) (ec99905_2041_1_1271 e)) (ec99905_2041_1_1127 e ec99905_2041_1_50 (ec99905_2041_1_456 e) (ec99905_2041_1_1034 e) (ec99905_2041_1_1122 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_2041_1_456 e)).2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_2041_1_1124 e) (ec99905_2041_1_907 e) (ec99905_2041_1_506 e) ec99905_2041_1_234 ec99905_2041_1_305 (ec99905_2041_1_1123 e (nat_lit 1) (ec99905_2041_1_907 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_2041_1_1304 e)) (ec99905_2041_1_1127 e ec99905_2041_1_18 (ec99905_2041_1_506 e) (ec99905_2041_1_922 e) (ec99905_2041_1_1271 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_2041_1_898 e) (ec99905_2041_1_469 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_s841 e ec_h0) (ec99905_2041_1_1166 e)))))))))))) ((by decide +kernel))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1809_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1809_s841_oai
