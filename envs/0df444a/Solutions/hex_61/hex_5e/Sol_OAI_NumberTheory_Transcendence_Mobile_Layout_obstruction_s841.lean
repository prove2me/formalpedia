-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.obstruction_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:10:55.332651+00:00
-- url     : https://prove2.me/submissions/599572fc-b325-4e99-b95c-858ab5fbe7e5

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
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_bc.hex_35.Def_OAIQ841OZ024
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
import Theorems.hex_61.hex_ee.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_chips_fit_s841
import Theorems.hex_85.hex_f0.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_2041_1_1809_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841
import Theorems.hex_80.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_lost_on_collapse_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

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

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl
theorem neg_rule (x : ℝ) : -x = -ₗ x := rfl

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
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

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

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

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
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## Size -/

/-! ## Perturbations -/

lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity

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

lemma kScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k :=
  ⟨e.large_s841, e.valid.k_ge⟩

private theorem ec99905_1801_1_2 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec99905_1801_1_19 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_1801_1_54 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_1801_1_41 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_1801_1_41 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_1801_1_41

private theorem ec99905_1801_1_98 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1801_1_22 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1801_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_22 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1801_1_22 e) → @LE.le Real Real.instLE (ec99905_1801_1_22 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_1801_1_22 e) ec99905_1801_1_20 ((by decide +kernel))).2

private theorem ec99905_1801_1_109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1801_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_22 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1801_1_98 e).2.1

private theorem ec99905_1801_1_121 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1801_1_114)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_1801_1_114)) ec99905_1801_1_114) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_1801_1_114

private theorem ec99905_1801_1_123 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1801_1_114) :=
  ec99905_1801_1_121.1

private theorem ec99905_1801_1_124 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_1801_1_114)) ec99905_1801_1_114 :=
  ec99905_1801_1_121.2

private theorem ec99905_1801_1_160 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_1801_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_1801_1_25)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_1801_1_114 ec99905_1801_1_25 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_1801_1_174 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 ec99905_1801_1_18 ec99905_1801_1_165 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

private theorem ec99905_1801_1_175 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

private theorem ec99905_1801_1_176 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_18 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165

private theorem ec99905_1801_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 ec99905_1801_1_15 ec99905_1801_1_167 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

private theorem ec99905_1801_1_182 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

private theorem ec99905_1801_1_184 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167

private theorem ec99905_1801_1_186 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1801_1_185 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1801_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_1801_1_185

private theorem ec99905_1801_1_187 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1801_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_1801_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_1801_1_185

private theorem ec99905_1801_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_1801_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1801_1_22 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_1801_1_122 (ec99905_1801_1_22 e) (ec99905_1801_1_2 e ec_h0) ec99905_1801_1_123

private theorem ec99905_1801_1_205 :
    @LE.le Real Real.instLE ec99905_1801_1_114 ec99905_1801_1_133 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_1801_1_133 ec99905_1801_1_114 ec99905_1801_1_124

private theorem ec99905_1801_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

private theorem ec99905_1801_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_35 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

private theorem ec99905_1801_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) ec99905_1801_1_35 (ec99905_1801_1_201 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

private theorem ec99905_1801_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e)

private theorem ec99905_1801_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1801_1_210 e)

private theorem ec99905_1801_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1801_1_22 e) ec99905_1801_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1801_1_98 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_122 (ec99905_1801_1_22 e) ec99905_1801_1_123 (ec99905_1801_1_2 e ec_h0))

private theorem ec99905_1801_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

private theorem ec99905_1801_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) ec99905_1801_1_53 (ec99905_1801_1_221 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

private theorem ec99905_1801_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

private theorem ec99905_1801_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)

private theorem ec99905_1801_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_227 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1801_1_227 e)

private theorem ec99905_1801_1_239 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 ec99905_1801_1_0 ec99905_1801_1_67 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67 ec99905_1801_1_174

private theorem ec99905_1801_1_240 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 ec99905_1801_1_11 ec99905_1801_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65 ec99905_1801_1_181

private theorem ec99905_1801_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) ec99905_1801_1_21 (ec99905_1801_1_170 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_209 e ec99905_1801_1_21 (ec99905_1801_1_38 e) (ec99905_1801_1_170 e) (ec99905_1801_1_208 e)

private theorem ec99905_1801_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_92 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

private theorem ec99905_1801_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_92 (ec99905_1801_1_248 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

private theorem ec99905_1801_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

private theorem ec99905_1801_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_92 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)

private theorem ec99905_1801_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_255 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1801_1_255 e)

private theorem ec99905_1801_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_77 (ec99905_1801_1_250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

private theorem ec99905_1801_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1801_1_77 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

private theorem ec99905_1801_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

private theorem ec99905_1801_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)

private theorem ec99905_1801_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1801_1_265 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_1801_1_265 e)

private theorem ec99905_1801_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) ec99905_1801_1_30 ec99905_1801_1_197 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_228 e ec99905_1801_1_30 (ec99905_1801_1_146 e) ec99905_1801_1_197 (ec99905_1801_1_226 e)

private theorem ec99905_1801_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) ec99905_1801_1_6 ec99905_1801_1_66 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_209 e ec99905_1801_1_6 (ec99905_1801_1_146 e) ec99905_1801_1_66 (ec99905_1801_1_249 e)

private theorem ec99905_1801_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) ec99905_1801_1_14 ec99905_1801_1_144 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_228 e ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144 (ec99905_1801_1_275 e)

private theorem ec99905_1801_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) ec99905_1801_1_3 ec99905_1801_1_64 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_228 e ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64 (ec99905_1801_1_277 e)

private theorem ec99905_1801_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_83 (ec99905_1801_1_245 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_83 (ec99905_1801_1_60 e) (ec99905_1801_1_245 e) (ec99905_1801_1_252 e)

private theorem ec99905_1801_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_69 (ec99905_1801_1_244 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_69 (ec99905_1801_1_163 e) (ec99905_1801_1_244 e) (ec99905_1801_1_263 e)

private theorem ec99905_1801_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e)) ec99905_1801_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_53 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_225 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_1801_1_278 e)

private theorem ec99905_1801_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)) (ec99905_1801_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_92 ec99905_1801_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_251 e ec99905_1801_1_63 (ec99905_1801_1_38 e) (ec99905_1801_1_241 e) (ec99905_1801_1_279 e)

private theorem ec99905_1801_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_63 (ec99905_1801_1_241 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_63 (ec99905_1801_1_38 e) (ec99905_1801_1_241 e) (ec99905_1801_1_279 e)

private theorem ec99905_1801_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_57 (ec99905_1801_1_238 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_57 ec99905_1801_1_114 (ec99905_1801_1_238 e) (ec99905_1801_1_280 e)

private theorem ec99905_1801_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_56 ec99905_1801_1_224 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_56 (ec99905_1801_1_146 e) ec99905_1801_1_224 (ec99905_1801_1_283 e)

private theorem ec99905_1801_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_28 (ec99905_1801_1_199 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_28 (ec99905_1801_1_192 e) (ec99905_1801_1_199 e) (ec99905_1801_1_284 e)

private theorem ec99905_1801_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_34 ec99905_1801_1_212 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212 (ec99905_1801_1_285 e)

private theorem ec99905_1801_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) (ec99905_1801_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77 ec99905_1801_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_266 e ec99905_1801_1_13 (ec99905_1801_1_136 e) (ec99905_1801_1_143 e) (ec99905_1801_1_286 e)

private theorem ec99905_1801_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_13 (ec99905_1801_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_13 (ec99905_1801_1_136 e) (ec99905_1801_1_143 e) (ec99905_1801_1_286 e)

private theorem ec99905_1801_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) ec99905_1801_1_1 ec99905_1801_1_70 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_267 e ec99905_1801_1_1 (ec99905_1801_1_44 e) ec99905_1801_1_70 (ec99905_1801_1_289 e)

private theorem ec99905_1801_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) (ec99905_1801_1_44 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77 ec99905_1801_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_266 e ec99905_1801_1_1 (ec99905_1801_1_44 e) ec99905_1801_1_70 (ec99905_1801_1_289 e)

private theorem ec99905_1801_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_16 ec99905_1801_1_166 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166 (ec99905_1801_1_287 e)

private theorem ec99905_1801_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e)) ec99905_1801_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_77 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_266 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206512)) (ec99905_1801_1_290 e)

private theorem ec99905_1801_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) ec99905_1801_1_12 ec99905_1801_1_75 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_253 e ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75 (ec99905_1801_1_292 e)

private theorem ec99905_1801_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e)) ec99905_1801_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1801_1_92 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1801_1_251 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42200)) (ec99905_1801_1_294 e)

private theorem ec99905_1801_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_1801_1_161 (ec99905_1801_1_146 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 14640) ec99905_1801_1_53 (ec99905_1801_1_221 e) (Nat.add ec99905_1801_1_198 ec99905_1801_1_193) ec99905_1801_1_161 (ec99905_1801_1_146 e) (Nat.add ec99905_1801_1_82 ec99905_1801_1_104) (ec99905_1801_1_61 ec99905_1801_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_1801_1_227 e) ec99905_1801_1_43 ec99905_1801_1_139 ec99905_1801_1_82 ec99905_1801_1_104 (ec99905_1801_1_225 e ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64 (ec99905_1801_1_277 e)) (ec99905_1801_1_235 e ec99905_1801_1_128 ec99905_1801_1_91 (nat_lit 64) (ec99905_1801_1_225 e ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144 (ec99905_1801_1_275 e)))) (ec99905_1801_1_229 e ec99905_1801_1_30 (ec99905_1801_1_146 e) ec99905_1801_1_197 (ec99905_1801_1_226 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_1801_1_233 e ec99905_1801_1_198 ec99905_1801_1_193 Bool.true Bool.true (ec99905_1801_1_233 e ec99905_1801_1_110 ec99905_1801_1_162 Bool.false Bool.true (ec99905_1801_1_230 e ec99905_1801_1_94 Bool.false (nat_lit 9) (ec99905_1801_1_234 e ec99905_1801_1_43 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_80 (nat_lit 0) (ec99905_1801_1_229 e ec99905_1801_1_3 ec99905_1801_1_43 ec99905_1801_1_64 (ec99905_1801_1_277 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_1801_1_227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_1801_1_43 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_1801_1_230 e ec99905_1801_1_158 Bool.true (nat_lit 63) (ec99905_1801_1_232 e ec99905_1801_1_138 ec99905_1801_1_42 ec99905_1801_1_106 ec99905_1801_1_78 (ec99905_1801_1_231 e ec99905_1801_1_128 ec99905_1801_1_88 (nat_lit 10) (ec99905_1801_1_229 e ec99905_1801_1_14 ec99905_1801_1_128 ec99905_1801_1_144 (ec99905_1801_1_275 e))) (ec99905_1801_1_235 e ec99905_1801_1_25 ec99905_1801_1_73 (nat_lit 7) (ec99905_1801_1_281 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_1801_1_15 ec99905_1801_1_167 (Nat.add ec99905_1801_1_68 ec99905_1801_1_48) ec99905_1801_1_138 ec99905_1801_1_42 (Nat.mul (nat_lit 10) ec99905_1801_1_50) (Nat.mul (nat_lit 7) ec99905_1801_1_32) (ec99905_1801_1_186 ec99905_1801_1_128 ec99905_1801_1_50 (nat_lit 10) (ec99905_1801_1_184 ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65 ec99905_1801_1_181)) (ec99905_1801_1_187 ec99905_1801_1_25 ec99905_1801_1_32 (nat_lit 7) (ec99905_1801_1_182 (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_1801_1_240)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_1801_1_185 ec99905_1801_1_134 ec99905_1801_1_37 ec99905_1801_1_68 ec99905_1801_1_48 (ec99905_1801_1_187 ec99905_1801_1_128 ec99905_1801_1_49 (nat_lit 100) (ec99905_1801_1_182 ec99905_1801_1_11 ec99905_1801_1_128 ec99905_1801_1_65 ec99905_1801_1_181)) (ec99905_1801_1_186 ec99905_1801_1_25 ec99905_1801_1_33 (nat_lit 70) (ec99905_1801_1_184 (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_1801_1_240)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_1801_1_233 e ec99905_1801_1_164 ec99905_1801_1_96 Bool.false Bool.true (ec99905_1801_1_230 e ec99905_1801_1_159 Bool.false (nat_lit 9) (ec99905_1801_1_234 e ec99905_1801_1_39 (ec99905_1801_1_146 e) ec99905_1801_1_79 ec99905_1801_1_101 (ec99905_1801_1_231 e ec99905_1801_1_25 ec99905_1801_1_72 (nat_lit 300) (ec99905_1801_1_229 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec99905_1801_1_278 e))) (ec99905_1801_1_225 e ec99905_1801_1_30 (ec99905_1801_1_146 e) ec99905_1801_1_197 (ec99905_1801_1_226 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 1216) ec99905_1801_1_35 (ec99905_1801_1_201 e) (Nat.add ec99905_1801_1_154 ec99905_1801_1_151) ec99905_1801_1_39 (ec99905_1801_1_146 e) (Nat.mul (nat_lit 300) ec99905_1801_1_55) (ec99905_1801_1_40 ec99905_1801_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1801_1_210 e) ec99905_1801_1_25 ec99905_1801_1_55 (nat_lit 300) (ec99905_1801_1_207 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_1801_1_276 e))) (ec99905_1801_1_206 e ec99905_1801_1_6 (ec99905_1801_1_146 e) ec99905_1801_1_66 (ec99905_1801_1_249 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1801_1_210 e) ec99905_1801_1_154 ec99905_1801_1_151 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1801_1_210 e) ec99905_1801_1_145 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1801_1_210 e) ec99905_1801_1_41 (ec99905_1801_1_38 e) ec99905_1801_1_71 ec99905_1801_1_81 (ec99905_1801_1_213 e ec99905_1801_1_25 ec99905_1801_1_58 (nat_lit 100) (ec99905_1801_1_206 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec99905_1801_1_276 e))) (ec99905_1801_1_207 e ec99905_1801_1_21 (ec99905_1801_1_38 e) (ec99905_1801_1_170 e) (ec99905_1801_1_208 e)) (ec99905_1801_1_54 ec99905_1801_1_133 (ec99905_1801_1_38 e) (ec99905_1801_1_54 ec99905_1801_1_114 ec99905_1801_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_1801_1_114 ec99905_1801_1_41 ec99905_1801_1_160) ec99905_1801_1_205) (ec99905_1801_1_195 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1801_1_210 e) (ec99905_1801_1_59 e) (ec99905_1801_1_146 e) ec99905_1801_1_89 ec99905_1801_1_74 (ec99905_1801_1_213 e (ec99905_1801_1_38 e) ec99905_1801_1_84 (nat_lit 3) (ec99905_1801_1_206 e ec99905_1801_1_21 (ec99905_1801_1_38 e) (ec99905_1801_1_170 e) (ec99905_1801_1_208 e))) (ec99905_1801_1_207 e ec99905_1801_1_6 (ec99905_1801_1_146 e) ec99905_1801_1_66 (ec99905_1801_1_249 e)) (ec99905_1801_1_109 e)))))) (ec99905_1801_1_230 e ec99905_1801_1_85 Bool.true (nat_lit 2551) (ec99905_1801_1_232 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_25 (nat_lit 0) ec99905_1801_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_1801_1_227 e)) (ec99905_1801_1_281 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_1801_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1801_1_136 e) ec99905_1801_1_46 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_1801_1_136 e) ec99905_1801_1_46) (ec99905_1801_1_146 e) ec99905_1801_1_161 (ec99905_1801_1_19 (nat_lit 64) (ec99905_1801_1_136 e) ec99905_1801_1_25 (ec99905_1801_1_216 e ec_h0)) (ec99905_1801_1_296 e ec_h0)

private theorem ec99905_1801_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_1801_1_46 (ec99905_1801_1_136 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_1801_1_136 e) ec99905_1801_1_46 (ec99905_1801_1_297 e ec_h0)

private theorem ec99905_1801_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add ec99905_1801_1_108 ec99905_1801_1_111) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_272 e ec99905_1801_1_46 (ec99905_1801_1_136 e) ec99905_1801_1_108 ec99905_1801_1_111 (ec99905_1801_1_269 e ec99905_1801_1_25 ec99905_1801_1_90 (nat_lit 18446744073709551616) (ec99905_1801_1_264 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206512)) (ec99905_1801_1_290 e))) (ec99905_1801_1_288 e) (ec99905_1801_1_298 e ec_h0)

private theorem ec99905_1801_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add ec99905_1801_1_218 ec99905_1801_1_223) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_260 e ec99905_1801_1_218 ec99905_1801_1_223 Bool.true Bool.true (ec99905_1801_1_260 e ec99905_1801_1_196 ec99905_1801_1_132 Bool.false Bool.true (ec99905_1801_1_259 e ec99905_1801_1_191 Bool.false (nat_lit 99) (ec99905_1801_1_262 e ec99905_1801_1_133 (ec99905_1801_1_38 e) ec99905_1801_1_127 ec99905_1801_1_153 (ec99905_1801_1_254 e ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166 (ec99905_1801_1_287 e)) (ec99905_1801_1_282 e) (ec99905_1801_1_195 e ec_h0))) (ec99905_1801_1_259 e ec99905_1801_1_116 Bool.true (nat_lit 9929) (ec99905_1801_1_261 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_25 (nat_lit 0) ec99905_1801_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_1801_1_255 e)) (ec99905_1801_1_295 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec99905_1801_1_260 e ec99905_1801_1_173 ec99905_1801_1_190 Bool.true Bool.false (ec99905_1801_1_261 e ec99905_1801_1_134 ec99905_1801_1_37 ec99905_1801_1_130 ec99905_1801_1_119 (ec99905_1801_1_256 e ec99905_1801_1_128 ec99905_1801_1_115 (nat_lit 100) (ec99905_1801_1_254 e ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75 (ec99905_1801_1_292 e))) (ec99905_1801_1_257 e ec99905_1801_1_25 ec99905_1801_1_107 (nat_lit 70) (ec99905_1801_1_295 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2) (ec99905_1801_1_259 e ec99905_1801_1_188 Bool.false (nat_lit 99) (ec99905_1801_1_258 e ec99905_1801_1_114 ec99905_1801_1_133 ec99905_1801_1_140 ec99905_1801_1_131 (ec99905_1801_1_254 e ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212 (ec99905_1801_1_285 e)) (ec99905_1801_1_251 e ec99905_1801_1_16 ec99905_1801_1_133 ec99905_1801_1_166 (ec99905_1801_1_287 e)) ec99905_1801_1_124)))

private theorem ec99905_1801_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) ec99905_1801_1_274 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_255 e) (Nat.add ec99905_1801_1_247 ec99905_1801_1_274) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_260 e ec99905_1801_1_247 ec99905_1801_1_274 Bool.true Bool.false (ec99905_1801_1_300 e ec_h0)

private theorem ec99905_1801_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add ec99905_1801_1_217 ec99905_1801_1_168) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_268 e ec99905_1801_1_217 ec99905_1801_1_168 Bool.false Bool.true (ec99905_1801_1_271 e ec99905_1801_1_214 Bool.false (nat_lit 1) (ec99905_1801_1_273 e (ec99905_1801_1_163 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_1801_1_114 (ec99905_1801_1_44 e)) ec99905_1801_1_149 ec99905_1801_1_169 (ec99905_1801_1_264 e ec99905_1801_1_69 (ec99905_1801_1_163 e) (ec99905_1801_1_244 e) (ec99905_1801_1_263 e)) (ec99905_1801_1_270 e ec99905_1801_1_114 (ec99905_1801_1_44 e) ec99905_1801_1_135 ec99905_1801_1_102 (ec99905_1801_1_266 e ec99905_1801_1_57 ec99905_1801_1_114 (ec99905_1801_1_238 e) (ec99905_1801_1_280 e)) (ec99905_1801_1_291 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec99905_1801_1_114 (ec99905_1801_1_44 e)))) (ec99905_1801_1_299 e ec_h0)

private theorem ec99905_1801_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1801_1_265 e) (Nat.add ec99905_1801_1_180 ec99905_1801_1_237) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1801_1_268 e ec99905_1801_1_180 ec99905_1801_1_237 Bool.false Bool.true (ec99905_1801_1_271 e ec99905_1801_1_172 Bool.false (nat_lit 1) (ec99905_1801_1_273 e ec99905_1801_1_114 ec99905_1801_1_41 ec99905_1801_1_141 ec99905_1801_1_103 (ec99905_1801_1_264 e ec99905_1801_1_57 ec99905_1801_1_114 (ec99905_1801_1_238 e) (ec99905_1801_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1801_1_265 e) ec99905_1801_1_25 ec99905_1801_1_93 (nat_lit 100) (ec99905_1801_1_293 e)) ec99905_1801_1_160)) (ec99905_1801_1_302 e ec_h0)

private theorem ec99905_1801_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_1801_1_192 e) (ec99905_1801_1_136 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_1801_1_192 e) (ec99905_1801_1_136 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 42200) ec99905_1801_1_92 (ec99905_1801_1_248 e) (Nat.add ec99905_1801_1_247 ec99905_1801_1_274) (ec99905_1801_1_301 e ec_h0 (ec99905_1801_1_260 e ec99905_1801_1_236 ec99905_1801_1_243 Bool.false Bool.false (ec99905_1801_1_260 e ec99905_1801_1_203 ec99905_1801_1_189 Bool.false Bool.false (ec99905_1801_1_259 e ec99905_1801_1_200 Bool.false (nat_lit 49) (ec99905_1801_1_258 e (ec99905_1801_1_59 e) (ec99905_1801_1_146 e) ec99905_1801_1_156 ec99905_1801_1_150 (ec99905_1801_1_256 e (ec99905_1801_1_38 e) ec99905_1801_1_152 (nat_lit 3) (ec99905_1801_1_254 e ec99905_1801_1_63 (ec99905_1801_1_38 e) (ec99905_1801_1_241 e) (ec99905_1801_1_279 e))) (ec99905_1801_1_251 e ec99905_1801_1_56 (ec99905_1801_1_146 e) ec99905_1801_1_224 (ec99905_1801_1_283 e)) (ec99905_1801_1_109 e))) (ec99905_1801_1_259 e ec99905_1801_1_179 Bool.false (nat_lit 99) (ec99905_1801_1_258 e ec99905_1801_1_41 ec99905_1801_1_114 ec99905_1801_1_117 ec99905_1801_1_142 (ec99905_1801_1_256 e ec99905_1801_1_25 ec99905_1801_1_105 (nat_lit 100) (ec99905_1801_1_254 e (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42200)) (ec99905_1801_1_294 e))) (ec99905_1801_1_251 e ec99905_1801_1_34 ec99905_1801_1_114 ec99905_1801_1_212 (ec99905_1801_1_285 e)) ec99905_1801_1_160))) (ec99905_1801_1_260 e ec99905_1801_1_204 ec99905_1801_1_220 Bool.false Bool.false (ec99905_1801_1_259 e ec99905_1801_1_202 Bool.false (nat_lit 49) (ec99905_1801_1_262 e (ec99905_1801_1_60 e) (ec99905_1801_1_38 e) ec99905_1801_1_155 ec99905_1801_1_153 (ec99905_1801_1_254 e ec99905_1801_1_83 (ec99905_1801_1_60 e) (ec99905_1801_1_245 e) (ec99905_1801_1_252 e)) (ec99905_1801_1_282 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec99905_1801_1_44 e) (ec99905_1801_1_22 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_1801_1_17 e) (ec99905_1801_1_7 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.b_le (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_1801_1_17 e)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1801_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_133 (ec99905_1801_1_38 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_114 ec99905_1801_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 404) ec99905_1801_1_18 ec99905_1801_1_165 (Nat.add ec99905_1801_1_76 ec99905_1801_1_112) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_114 (nat_lit 0) (ec99905_1801_1_27 ec99905_1801_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_1801_1_177) (ec99905_1801_1_176 ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67 ec99905_1801_1_174) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_1801_1_177 ec99905_1801_1_76 ec99905_1801_1_112 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_1801_1_177 ec99905_1801_1_51 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_1801_1_177 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_25 (nat_lit 0) ec99905_1801_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_1801_1_177) (ec99905_1801_1_175 (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_1801_1_239) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec99905_1801_1_177 ec99905_1801_1_41 ec99905_1801_1_114 ec99905_1801_1_52 ec99905_1801_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_1801_1_177 ec99905_1801_1_25 ec99905_1801_1_36 (nat_lit 100) (ec99905_1801_1_176 (nat_lit 1) ec99905_1801_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec99905_1801_1_239)) (ec99905_1801_1_175 ec99905_1801_1_0 ec99905_1801_1_114 ec99905_1801_1_67 ec99905_1801_1_174) ec99905_1801_1_160))) ec99905_1801_1_205) (ec99905_1801_1_195 e ec_h0)))))) (ec99905_1801_1_259 e ec99905_1801_1_219 Bool.false (nat_lit 49) (ec99905_1801_1_262 e (ec99905_1801_1_146 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1801_1_60 e) ec99905_1801_1_137) ec99905_1801_1_147 ec99905_1801_1_194 (ec99905_1801_1_254 e ec99905_1801_1_56 (ec99905_1801_1_146 e) ec99905_1801_1_224 (ec99905_1801_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_1801_1_255 e) (ec99905_1801_1_60 e) ec99905_1801_1_137 ec99905_1801_1_157 ec99905_1801_1_126 (ec99905_1801_1_251 e ec99905_1801_1_83 (ec99905_1801_1_60 e) (ec99905_1801_1_245 e) (ec99905_1801_1_252 e)) (ec99905_1801_1_257 e ec99905_1801_1_128 ec99905_1801_1_113 (nat_lit 2) (ec99905_1801_1_251 e ec99905_1801_1_12 ec99905_1801_1_128 ec99905_1801_1_75 (ec99905_1801_1_292 e)))) (ec99905_1801_1_19 (nat_lit 2) (ec99905_1801_1_136 e) (ec99905_1801_1_44 e) (ec99905_1801_1_216 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 73786976294838206512) ec99905_1801_1_77 (ec99905_1801_1_250 e) (Nat.add ec99905_1801_1_242 ec99905_1801_1_246) (ec99905_1801_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_1801_1_44 e)) ec99905_1801_1_111 (Nat.mul (nat_lit 4) ec99905_1801_1_100) (ec99905_1801_1_288 e) (ec99905_1801_1_269 e (ec99905_1801_1_44 e) ec99905_1801_1_100 (nat_lit 4) (ec99905_1801_1_264 e ec99905_1801_1_1 (ec99905_1801_1_44 e) ec99905_1801_1_70 (ec99905_1801_1_289 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_1801_1_268 e ec99905_1801_1_242 ec99905_1801_1_246 Bool.true Bool.true (ec99905_1801_1_268 e ec99905_1801_1_183 ec99905_1801_1_222 Bool.true Bool.true (ec99905_1801_1_271 e ec99905_1801_1_171 Bool.true (nat_lit 1) (ec99905_1801_1_272 e (ec99905_1801_1_136 e) (ec99905_1801_1_192 e) ec99905_1801_1_118 ec99905_1801_1_125 (ec99905_1801_1_264 e ec99905_1801_1_13 (ec99905_1801_1_136 e) (ec99905_1801_1_143 e) (ec99905_1801_1_286 e)) (ec99905_1801_1_266 e ec99905_1801_1_28 (ec99905_1801_1_192 e) (ec99905_1801_1_199 e) (ec99905_1801_1_284 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_1801_1_192 e) (ec99905_1801_1_136 e) h))) (ec99905_1801_1_268 e ec99905_1801_1_120 ec99905_1801_1_215 Bool.true Bool.false (ec99905_1801_1_271 e ec99905_1801_1_99 Bool.true (nat_lit 18446744073709551415) (ec99905_1801_1_272 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1801_1_25 (nat_lit 0) ec99905_1801_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_1801_1_265 e)) (ec99905_1801_1_293 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_1801_1_271 e ec99905_1801_1_211 Bool.false (nat_lit 1) (ec99905_1801_1_273 e (ec99905_1801_1_192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_1801_1_163 e) (ec99905_1801_1_44 e)) ec99905_1801_1_129 ec99905_1801_1_178 (ec99905_1801_1_264 e ec99905_1801_1_28 (ec99905_1801_1_192 e) (ec99905_1801_1_199 e) (ec99905_1801_1_284 e)) (ec99905_1801_1_270 e (ec99905_1801_1_163 e) (ec99905_1801_1_44 e) ec99905_1801_1_148 ec99905_1801_1_102 (ec99905_1801_1_266 e ec99905_1801_1_69 (ec99905_1801_1_163 e) (ec99905_1801_1_244 e) (ec99905_1801_1_263 e)) (ec99905_1801_1_291 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_1801_1_163 e) (ec99905_1801_1_44 e)))))) (ec99905_1801_1_303 e ec_h0))))))))) ((by decide +kernel))

private theorem ec99905_1892_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.kScale e ec_h0

private theorem ec99905_1892_1_5 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1892_1_0 e ec_h0).1

private theorem ec99905_1892_1_19 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_12 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LE.le Real Real.instLE (ec99905_1892_1_12 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_1892_1_12 e)

private theorem ec99905_1892_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) ec99905_1892_1_10)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) ec99905_1892_1_10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_1892_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_12 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_1892_1_12 e) → @LE.le Real Real.instLE (ec99905_1892_1_12 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) ec99905_1892_1_10) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1892_1_19 e ec99905_1892_1_10 ((by decide +kernel))).2

private theorem ec99905_1892_1_42 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1892_1_39)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_1892_1_39)) ec99905_1892_1_39) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_1892_1_39

private theorem ec99905_1892_1_43 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_1892_1_39) :=
  ec99905_1892_1_42.1

private theorem ec99905_1892_1_56 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_1892_1_51 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1892_1_51 e))) (ec99905_1892_1_51 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_1892_1_51 e)

private theorem ec99905_1892_1_57 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_1892_1_51 e))) (ec99905_1892_1_51 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_1892_1_56 e).2

private theorem ec99905_1892_1_89 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_55 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_1892_1_11 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_1892_1_55 e) (ec99905_1892_1_11 e) (ec99905_1892_1_0 e ec_h0).2 (ec99905_1892_1_56 e).1

private theorem ec99905_1892_1_93 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_1892_1_12 e) ec99905_1892_1_10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_1892_1_33 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1892_1_41 (ec99905_1892_1_12 e) ec99905_1892_1_43 (ec99905_1892_1_5 e ec_h0))

private theorem ec99905_1892_1_97 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) ec99905_1892_1_14 (ec99905_1892_1_95 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

private theorem ec99905_1892_1_98 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

private theorem ec99905_1892_1_99 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1892_1_14 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

private theorem ec99905_1892_1_100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1892_1_14 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e)

private theorem ec99905_1892_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) ec99905_1892_1_8 (ec99905_1892_1_79 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_98 e ec99905_1892_1_8 (ec99905_1892_1_51 e) (ec99905_1892_1_79 e) (ec99905_1892_1_97 e)

private theorem ec99905_1892_1_113 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

private theorem ec99905_1892_1_115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_1892_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

private theorem ec99905_1892_1_116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 290012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 290012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 290012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1892_1_34 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

private theorem ec99905_1892_1_117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_34 (ec99905_1892_1_112 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)

private theorem ec99905_1892_1_118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_1892_1_114 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1892_1_114 e)

private theorem ec99905_1892_1_127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) ec99905_1892_1_2 (ec99905_1892_1_30 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_98 e ec99905_1892_1_2 (ec99905_1892_1_64 e) (ec99905_1892_1_30 e) (ec99905_1892_1_111 e)

private theorem ec99905_1892_1_128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_32 (ec99905_1892_1_109 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_32 (ec99905_1892_1_78 e) (ec99905_1892_1_109 e) (ec99905_1892_1_117 e)

private theorem ec99905_1892_1_129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_29 (ec99905_1892_1_107 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_29 ec99905_1892_1_39 (ec99905_1892_1_107 e) (ec99905_1892_1_128 e)

private theorem ec99905_1892_1_130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_27 (ec99905_1892_1_105 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_27 ec99905_1892_1_48 (ec99905_1892_1_105 e) (ec99905_1892_1_129 e)

private theorem ec99905_1892_1_131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_22 (ec99905_1892_1_102 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_22 (ec99905_1892_1_24 e) (ec99905_1892_1_102 e) (ec99905_1892_1_130 e)

private theorem ec99905_1892_1_132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e)) (ec99905_1892_1_20 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_1892_1_34 ec99905_1892_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_116 e ec99905_1892_1_15 (ec99905_1892_1_20 e) (ec99905_1892_1_94 e) (ec99905_1892_1_131 e)

private theorem ec99905_1892_1_133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_15 (ec99905_1892_1_94 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_15 (ec99905_1892_1_20 e) (ec99905_1892_1_94 e) (ec99905_1892_1_131 e)

private theorem ec99905_1892_1_134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_9 (ec99905_1892_1_77 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_9 (ec99905_1892_1_58 e) (ec99905_1892_1_77 e) (ec99905_1892_1_133 e)

private theorem ec99905_1892_1_135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) ec99905_1892_1_1 (ec99905_1892_1_71 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_113 e ec99905_1892_1_1 ec99905_1892_1_13 (ec99905_1892_1_71 e) (ec99905_1892_1_134 e)

private theorem ec99905_1892_1_136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_87 ec99905_1892_1_82) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_120 e ec99905_1892_1_87 ec99905_1892_1_82 Bool.false Bool.false (ec99905_1892_1_121 e ec99905_1892_1_84 Bool.false (nat_lit 699) (ec99905_1892_1_123 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_1892_1_13) ec99905_1892_1_39 ec99905_1892_1_50 ec99905_1892_1_73 (ec99905_1892_1_122 e ec99905_1892_1_13 ec99905_1892_1_47 (nat_lit 100) (ec99905_1892_1_115 e ec99905_1892_1_1 ec99905_1892_1_13 (ec99905_1892_1_71 e) (ec99905_1892_1_134 e))) (ec99905_1892_1_116 e ec99905_1892_1_29 ec99905_1892_1_39 (ec99905_1892_1_107 e) (ec99905_1892_1_128 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_1892_1_39 ec99905_1892_1_13 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))))) (ec99905_1892_1_123 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_1892_1_20 e)) (ec99905_1892_1_58 e) ec99905_1892_1_65 ec99905_1892_1_49 (ec99905_1892_1_122 e (ec99905_1892_1_20 e) ec99905_1892_1_60 (nat_lit 1000) (ec99905_1892_1_115 e ec99905_1892_1_15 (ec99905_1892_1_20 e) (ec99905_1892_1_94 e) (ec99905_1892_1_131 e))) (ec99905_1892_1_116 e ec99905_1892_1_9 (ec99905_1892_1_58 e) (ec99905_1892_1_77 e) (ec99905_1892_1_133 e)) (ec99905_1892_1_33 e).2.1)

private theorem ec99905_1892_1_137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) ec99905_1892_1_108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_104 ec99905_1892_1_108) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_1892_1_120 e ec99905_1892_1_104 ec99905_1892_1_108 Bool.false Bool.false (ec99905_1892_1_136 e)

private theorem ec99905_1892_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_88 ec99905_1892_1_83) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1892_1_120 e ec99905_1892_1_88 ec99905_1892_1_83 Bool.false Bool.false (ec99905_1892_1_121 e ec99905_1892_1_86 Bool.false (nat_lit 699) (ec99905_1892_1_125 e ec99905_1892_1_48 (ec99905_1892_1_20 e) ec99905_1892_1_70 ec99905_1892_1_62 (ec99905_1892_1_115 e ec99905_1892_1_27 ec99905_1892_1_48 (ec99905_1892_1_105 e) (ec99905_1892_1_129 e)) (ec99905_1892_1_132 e) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_1892_1_41 (ec99905_1892_1_12 e) (ec99905_1892_1_5 e ec_h0) ec99905_1892_1_43))) (ec99905_1892_1_125 e (ec99905_1892_1_58 e) (ec99905_1892_1_24 e) ec99905_1892_1_52 ec99905_1892_1_67 (ec99905_1892_1_115 e ec99905_1892_1_9 (ec99905_1892_1_58 e) (ec99905_1892_1_77 e) (ec99905_1892_1_133 e)) (ec99905_1892_1_116 e ec99905_1892_1_22 (ec99905_1892_1_24 e) (ec99905_1892_1_102 e) (ec99905_1892_1_130 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 0) (ec99905_1892_1_51 e) (ec99905_1892_1_18 e) (ec99905_1892_1_93 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec99905_1892_1_14 (ec99905_1892_1_95 e) (Nat.add ec99905_1892_1_61 ec99905_1892_1_46) (ec99905_1892_1_51 e) (ec99905_1892_1_18 e) (ec99905_1892_1_21 ec99905_1892_1_8) (ec99905_1892_1_17 (nat_lit 1)) (ec99905_1892_1_99 e ec99905_1892_1_8 (ec99905_1892_1_51 e) (ec99905_1892_1_79 e) (ec99905_1892_1_97 e)) (ec99905_1892_1_100 e (nat_lit 1) (ec99905_1892_1_18 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_1892_1_127 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_1892_1_96 e) ec99905_1892_1_61 ec99905_1892_1_46 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_1892_1_96 e) (ec99905_1892_1_51 e) (ec99905_1892_1_64 e) ec99905_1892_1_31 ec99905_1892_1_26 (ec99905_1892_1_100 e ec99905_1892_1_8 (ec99905_1892_1_51 e) (ec99905_1892_1_79 e) (ec99905_1892_1_97 e)) (ec99905_1892_1_99 e ec99905_1892_1_2 (ec99905_1892_1_64 e) (ec99905_1892_1_30 e) (ec99905_1892_1_111 e)) (ec99905_1892_1_57 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_1892_1_96 e) (ec99905_1892_1_64 e) (ec99905_1892_1_18 e) ec99905_1892_1_25 ec99905_1892_1_23 (ec99905_1892_1_100 e ec99905_1892_1_2 (ec99905_1892_1_64 e) (ec99905_1892_1_30 e) (ec99905_1892_1_111 e)) (ec99905_1892_1_99 e (nat_lit 1) (ec99905_1892_1_18 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_1892_1_127 e)) (ec99905_1892_1_89 e ec_h0))))))

private theorem ec99905_1892_1_139 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_81 ec99905_1892_1_103) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1892_1_120 e ec99905_1892_1_81 ec99905_1892_1_103 Bool.false Bool.false (ec99905_1892_1_121 e ec99905_1892_1_80 Bool.false (nat_lit 99) (ec99905_1892_1_119 e (ec99905_1892_1_59 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_1892_1_20 e)) ec99905_1892_1_38 ec99905_1892_1_66 (ec99905_1892_1_115 e (nat_lit 1) (ec99905_1892_1_59 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290012)) (ec99905_1892_1_135 e)) (ec99905_1892_1_118 e (ec99905_1892_1_20 e) ec99905_1892_1_62 (nat_lit 3) (ec99905_1892_1_132 e)) (ec99905_1892_1_19 e ec99905_1892_1_7 ((by decide +kernel))).2.2.1)) (ec99905_1892_1_138 e ec_h0)

private theorem ec99905_1892_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_1892_1_114 e) (Nat.add ec99905_1892_1_104 ec99905_1892_1_108) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_1892_1_137 e (ec99905_1892_1_139 e ec_h0)

private theorem ec99905_1892_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_1892_1_76 e) (ec99905_1892_1_16 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_1892_1_76 e) (ec99905_1892_1_16 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 290012) ec99905_1892_1_34 (ec99905_1892_1_112 e) (Nat.add ec99905_1892_1_110 ec99905_1892_1_126) (ec99905_1892_1_120 e ec99905_1892_1_110 ec99905_1892_1_126 Bool.true Bool.false (ec99905_1892_1_120 e ec99905_1892_1_101 ec99905_1892_1_106 Bool.true Bool.false (ec99905_1892_1_120 e ec99905_1892_1_90 ec99905_1892_1_63 Bool.true Bool.true (ec99905_1892_1_124 e (ec99905_1892_1_24 e) (ec99905_1892_1_78 e) ec99905_1892_1_68 ec99905_1892_1_74 (ec99905_1892_1_115 e ec99905_1892_1_22 (ec99905_1892_1_24 e) (ec99905_1892_1_102 e) (ec99905_1892_1_130 e)) (ec99905_1892_1_116 e ec99905_1892_1_32 (ec99905_1892_1_78 e) (ec99905_1892_1_109 e) (ec99905_1892_1_117 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_1892_1_18 e) (ec99905_1892_1_76 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_1892_1_76 e) (ec99905_1892_1_16 e) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1892_1_64 e) (ec99905_1892_1_18 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_1892_1_51 e) (ec99905_1892_1_64 e) (ec99905_1892_1_93 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_1892_1_64 e) (ec99905_1892_1_51 e) (ec99905_1892_1_57 e))) (ec99905_1892_1_89 e ec_h0)))) (ec99905_1892_1_121 e ec99905_1892_1_54 Bool.true (nat_lit 69999) (ec99905_1892_1_124 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_1892_1_13 (nat_lit 0) ec99905_1892_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_1892_1_114 e)) (ec99905_1892_1_116 e ec99905_1892_1_1 ec99905_1892_1_13 (ec99905_1892_1_71 e) (ec99905_1892_1_134 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec99905_1892_1_120 e ec99905_1892_1_92 ec99905_1892_1_85 Bool.false Bool.false (ec99905_1892_1_121 e ec99905_1892_1_91 Bool.false (nat_lit 699) (ec99905_1892_1_123 e ec99905_1892_1_39 ec99905_1892_1_48 ec99905_1892_1_72 ec99905_1892_1_69 (ec99905_1892_1_115 e ec99905_1892_1_29 ec99905_1892_1_39 (ec99905_1892_1_107 e) (ec99905_1892_1_128 e)) (ec99905_1892_1_116 e ec99905_1892_1_27 ec99905_1892_1_48 (ec99905_1892_1_105 e) (ec99905_1892_1_129 e)) ec99905_1892_1_42.2)) (ec99905_1892_1_119 e (ec99905_1892_1_78 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec99905_1892_1_59 e)) ec99905_1892_1_75 ec99905_1892_1_44 (ec99905_1892_1_115 e ec99905_1892_1_32 (ec99905_1892_1_78 e) (ec99905_1892_1_109 e) (ec99905_1892_1_117 e)) (ec99905_1892_1_118 e (ec99905_1892_1_59 e) ec99905_1892_1_40 (nat_lit 100) (ec99905_1892_1_116 e (nat_lit 1) (ec99905_1892_1_59 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 290012)) (ec99905_1892_1_135 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_1892_1_53 e) ec99905_1892_1_6 ((by decide +kernel))).2.2.1))) (ec99905_1892_1_140 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma setup_valid : e.setup.Valid where
  pos := e.valid.b_pos
  idle := inferInstanceAs (Nonempty e.Idle)
  slack := by
    change 100 + (Fintype.card e.B : ℝ) + Fintype.card e.B ≤ (e.s:ℝ)^3
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_1801_1_192 e) (ec99905_1801_1_136 e)) (ec99905_1801_1_304 e ec_h0)))
  size := by
    change ((e.s:ℝ)^3)^100 ≤ log e.k
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_1892_1_76 e) (ec99905_1892_1_16 e)) (ec99905_1892_1_141 e ec_h0)))
  length := by
    change 10 * ((e.k:ℝ)^(Fintype.card e.B + 1) + log (Fintype.card e.Idle)) ≤
      (e.k:ℝ)^10 * e.ℓ
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_2041_1_1129 e) (ec99905_2041_1_654 e)) (ec99905_2041_1_1809_s841 e ec_h0)))

/-! ## Rank losses -/

omit [Big e] in
lemma chip_nonneg : 0 ≤ e.chip :=
  mul_nonneg (by positivity) e.dust_nonneg

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec23643_5585_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5585_1_250 e) ec23643_5585_1_231) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_5585_1_250 e) ec23643_5585_1_231 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec23643_5585_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_29 (ec23643_5585_1_416 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_0 (ec23643_5585_1_363 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e)

private theorem ec23643_5585_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT (ec23643_5585_1_211 e) (ec23643_5585_1_358 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec23643_5585_1_358 e) (ec23643_5585_1_211 e) h

private theorem ec23643_5585_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (Nat.add ec23643_5585_1_92 ec23643_5585_1_194) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_250 e) (nat_lit 0) (ec23643_5585_1_41 ec23643_5585_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_5585_1_419 e)) (ec23643_5585_1_420 e ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_419 e) ec23643_5585_1_92 ec23643_5585_1_194 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_419 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_358 e) (nat_lit 0) ec23643_5585_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_5585_1_419 e)) (ec23643_5585_1_422 e (nat_lit 1) (ec23643_5585_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_5585_1_469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_211 e) (ec23643_5585_1_358 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec23643_5585_1_48 e) ec23643_5585_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 1))).1 (ec23643_5585_1_587 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5585_1_419 e) (ec23643_5585_1_358 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_5585_1_250 e)) ec23643_5585_1_62 ec23643_5585_1_152 (ec23643_5585_1_420 e (nat_lit 1) (ec23643_5585_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_5585_1_469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_419 e) (ec23643_5585_1_250 e) ec23643_5585_1_103 (nat_lit 2) (ec23643_5585_1_422 e ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_5585_1_358 e) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 0) (ec23643_5585_1_353 e))))

private theorem ec23643_5585_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_358 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_5585_1_358 e) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 1) (ec23643_5585_1_353 e) ((by decide +kernel))).1 (ec23643_5585_1_589 e h)

/-! ## The mobile obstruction -/

private theorem ec23643_11235_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec23643_11235_1_43 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec23643_11235_1_48 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0)

private theorem ec23643_11235_1_52 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec23643_11235_1_56 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec23643_11235_1_43 (nat_lit 64)

private theorem ec23643_11235_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (ec23643_11235_1_54 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec23643_11235_1_54 e)

private theorem ec23643_11235_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_124 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec23643_11235_1_102 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec23643_11235_1_102 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec23643_11235_1_102

private theorem ec23643_11235_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_138 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec23643_11235_1_75 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_150 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s ec23643_11235_1_75 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_205 :
    ∀ (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec23643_11235_1_29 d) ec23643_11235_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_29 d) ec23643_11235_1_63) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec23643_11235_1_29 d) ec23643_11235_1_63

private theorem ec23643_11235_1_211 :
    @LE.le Real Real.instLE ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec23643_11235_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_11235_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (ec23643_11235_1_54 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_90 e ec23643_11235_1_30 ((by decide +kernel))

private theorem ec23643_11235_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_11235_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (ec23643_11235_1_54 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_11235_1_90 e ec23643_11235_1_32 ((by decide +kernel))).2

private theorem ec23643_11235_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_11235_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_11235_1_275 e).2.2.1

private theorem ec23643_11235_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_11235_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_11235_1_276 e).2.1

private theorem ec23643_11235_1_302 :
    ∀ (d : Nat), @Eq Real (ec23643_11235_1_291 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_291 d) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec23643_11235_1_291 d)

private theorem ec23643_11235_1_312 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_11235_1_308)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_11235_1_308)) ec23643_11235_1_308) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec23643_11235_1_308

private theorem ec23643_11235_1_316 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_11235_1_308)) ec23643_11235_1_308 :=
  ec23643_11235_1_312.2

private theorem ec23643_11235_1_317 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_11235_1_308) :=
  ec23643_11235_1_312.1

private theorem ec23643_11235_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg Real Real.instNeg (ec23643_11235_1_336 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_336 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec23643_11235_1_336 e)

private theorem ec23643_11235_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_11235_1_369 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_11235_1_369 e))) (ec23643_11235_1_369 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_11235_1_369 e)

private theorem ec23643_11235_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_11235_1_369 e))) (ec23643_11235_1_369 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_11235_1_382 e).2

private theorem ec23643_11235_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_11235_1_380 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_380 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec23643_11235_1_380 e)

private theorem ec23643_11235_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec23643_11235_1_380 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_380 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec23643_11235_1_380 e)

private theorem ec23643_11235_1_426 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23643_11235_1_308) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec23643_11235_1_63)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec23643_11235_1_308 ec23643_11235_1_63 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec23643_11235_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec23643_11235_1_104 (ec23643_11235_1_339 e)) (ec23643_11235_1_339 e) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec23643_11235_1_104 (ec23643_11235_1_339 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec23643_11235_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_475 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec23643_11235_1_475 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec23643_11235_1_475 e)

private theorem ec23643_11235_1_491 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459

private theorem ec23643_11235_1_492 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 ec23643_11235_1_47 ec23643_11235_1_459 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459

private theorem ec23643_11235_1_493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459

private theorem ec23643_11235_1_495 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_490 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_11235_1_490

private theorem ec23643_11235_1_500 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_11235_1_490

private theorem ec23643_11235_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_45 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)

private theorem ec23643_11235_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) ec23643_11235_1_45 (ec23643_11235_1_486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)

private theorem ec23643_11235_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_45 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)

private theorem ec23643_11235_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_508 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_508 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_508 e)

private theorem ec23643_11235_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_11235_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec23643_11235_1_314 (ec23643_11235_1_54 e) (ec23643_11235_1_14 e ec_h0) ec23643_11235_1_317

private theorem ec23643_11235_1_527 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) d_1 t :=
  fun (d : Nat) ↦ ec23643_11235_1_136 (ec23643_11235_1_494 d)

private theorem ec23643_11235_1_530 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75 d_1) :=
  fun (d : Nat) ↦ ec23643_11235_1_122 (ec23643_11235_1_494 d)

private theorem ec23643_11235_1_531 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) ec23643_11235_1_75 (ec23643_11235_1_494 d) :=
  fun (d : Nat) ↦ ec23643_11235_1_150 (ec23643_11235_1_494 d)

private theorem ec23643_11235_1_536 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75 d_1) :=
  fun (d : Nat) ↦ ec23643_11235_1_130 (ec23643_11235_1_494 d)

private theorem ec23643_11235_1_540 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_532 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_532 d)

private theorem ec23643_11235_1_543 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_532 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_532 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_532 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_532 d)

private theorem ec23643_11235_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec23643_11235_1_61 (ec23643_11235_1_520 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_11235_1_61 (ec23643_11235_1_520 e d)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec23643_11235_1_61 (ec23643_11235_1_520 e d)

private theorem ec23643_11235_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_41 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)

private theorem ec23643_11235_1_555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_41 (ec23643_11235_1_541 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)

private theorem ec23643_11235_1_557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_41 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)

private theorem ec23643_11235_1_559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_556 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_556 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_556 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_556 e d)

private theorem ec23643_11235_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_73 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)

private theorem ec23643_11235_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)

private theorem ec23643_11235_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) ec23643_11235_1_73 (ec23643_11235_1_549 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)

private theorem ec23643_11235_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) ec23643_11235_1_67 (ec23643_11235_1_547 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)

private theorem ec23643_11235_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)

private theorem ec23643_11235_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)

private theorem ec23643_11235_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)

private theorem ec23643_11235_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_73 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)

private theorem ec23643_11235_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_570 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_570 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_570 e)

private theorem ec23643_11235_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_566 e)

private theorem ec23643_11235_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec23643_11235_1_276 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_314 (ec23643_11235_1_54 e) ec23643_11235_1_317 (ec23643_11235_1_14 e ec_h0))

private theorem ec23643_11235_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)

private theorem ec23643_11235_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) ec23643_11235_1_72 (ec23643_11235_1_594 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)

private theorem ec23643_11235_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)

private theorem ec23643_11235_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)

private theorem ec23643_11235_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_608 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_608 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_608 e)

private theorem ec23643_11235_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448904) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)

private theorem ec23643_11235_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448904) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)

private theorem ec23643_11235_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) ec23643_11235_1_71 (ec23643_11235_1_597 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)

private theorem ec23643_11235_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448904) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)

private theorem ec23643_11235_1_638 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 ec23643_11235_1_123 ec23643_11235_1_622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

private theorem ec23643_11235_1_639 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

private theorem ec23643_11235_1_640 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

private theorem ec23643_11235_1_641 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

private theorem ec23643_11235_1_642 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec23643_11235_1_637

private theorem ec23643_11235_1_643 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_11235_1_637

private theorem ec23643_11235_1_644 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_11235_1_637

private theorem ec23643_11235_1_645 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec23643_11235_1_637

private theorem ec23643_11235_1_646 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_11235_1_637

private theorem ec23643_11235_1_647 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec23643_11235_1_637

private theorem ec23643_11235_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_608 e) ec23643_11235_1_63 ec23643_11235_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_608 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_11235_1_63) (Nat.mul n ec23643_11235_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_608 e) ec23643_11235_1_63 ec23643_11235_1_132

private theorem ec23643_11235_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)

private theorem ec23643_11235_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)

private theorem ec23643_11235_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) ec23643_11235_1_115 (ec23643_11235_1_629 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)

private theorem ec23643_11235_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)

private theorem ec23643_11235_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) ec23643_11235_1_148 (ec23643_11235_1_631 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)

private theorem ec23643_11235_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_148 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)

private theorem ec23643_11235_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_148 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)

private theorem ec23643_11235_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)

private theorem ec23643_11235_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_129 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)

private theorem ec23643_11235_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)

private theorem ec23643_11235_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) ec23643_11235_1_129 (ec23643_11235_1_658 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)

private theorem ec23643_11235_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_129 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)

private theorem ec23643_11235_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 ec23643_11235_1_25 ec23643_11235_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 ec23643_11235_1_25 ec23643_11235_1_318 ec23643_11235_1_172 ec23643_11235_1_492

private theorem ec23643_11235_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) ec23643_11235_1_63 ec23643_11235_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_11235_1_63) (Nat.mul n ec23643_11235_1_209) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_693 e ec23643_11235_1_63 ec23643_11235_1_209

private theorem ec23643_11235_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_40 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)

private theorem ec23643_11235_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_40 (ec23643_11235_1_699 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)

private theorem ec23643_11235_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_40 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)

private theorem ec23643_11235_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_701 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_11235_1_701 e d)

private theorem ec23643_11235_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) ec23643_11235_1_13 ec23643_11235_1_185 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) ec23643_11235_1_13 (ec23643_11235_1_369 e) ec23643_11235_1_185 (ec23643_11235_1_511 e)

private theorem ec23643_11235_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_136 (ec23643_11235_1_707 e d)

private theorem ec23643_11235_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_122 (ec23643_11235_1_707 e d)

private theorem ec23643_11235_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_75 (ec23643_11235_1_707 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_150 (ec23643_11235_1_707 e d)

private theorem ec23643_11235_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_130 (ec23643_11235_1_707 e d)

private theorem ec23643_11235_1_716 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) ec23643_11235_1_46 (ec23643_11235_1_313 d) :=
  fun (d : Nat) ↦ ec23643_11235_1_527 d ec23643_11235_1_46 (ec23643_11235_1_291 d) (ec23643_11235_1_313 d) (ec23643_11235_1_531 d)

private theorem ec23643_11235_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_139 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)

private theorem ec23643_11235_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_139 (ec23643_11235_1_715 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)

private theorem ec23643_11235_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_139 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)

private theorem ec23643_11235_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)

private theorem ec23643_11235_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_723 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_723 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_723 e d)

private theorem ec23643_11235_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_723 e d)

private theorem ec23643_11235_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_723 e d)

private theorem ec23643_11235_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_723 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_723 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_723 e d)

private theorem ec23643_11235_1_732 :
    @LE.le Real Real.instLE ec23643_11235_1_102 ec23643_11235_1_330 :=
  ec23643_11235_1_124 ec23643_11235_1_308 ec23643_11235_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_11235_1_308 ec23643_11235_1_102 ec23643_11235_1_426) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_11235_1_330 ec23643_11235_1_308 ec23643_11235_1_316)

private theorem ec23643_11235_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_5 ec23643_11235_1_208 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_5 (ec23643_11235_1_465 e d) ec23643_11235_1_208 (ec23643_11235_1_555 e d)

private theorem ec23643_11235_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) ec23643_11235_1_49 (ec23643_11235_1_483 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_567 e ec23643_11235_1_49 (ec23643_11235_1_111 e) (ec23643_11235_1_483 e) (ec23643_11235_1_569 e)

private theorem ec23643_11235_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) ec23643_11235_1_50 (ec23643_11235_1_352 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_571 e ec23643_11235_1_50 (ec23643_11235_1_357 e) (ec23643_11235_1_352 e) (ec23643_11235_1_568 e)

private theorem ec23643_11235_1_746 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) ec23643_11235_1_26 ec23643_11235_1_180 :=
  fun (d : Nat) ↦ ec23643_11235_1_527 d ec23643_11235_1_26 (ec23643_11235_1_29 d) ec23643_11235_1_180 (ec23643_11235_1_716 d)

private theorem ec23643_11235_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) ec23643_11235_1_36 (ec23643_11235_1_470 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_612 e ec23643_11235_1_36 (ec23643_11235_1_357 e) (ec23643_11235_1_470 e) (ec23643_11235_1_607 e)

private theorem ec23643_11235_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) ec23643_11235_1_33 (ec23643_11235_1_485 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_616 e ec23643_11235_1_33 (ec23643_11235_1_336 e) (ec23643_11235_1_485 e) (ec23643_11235_1_617 e)

private theorem ec23643_11235_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec23643_11235_1_102 (ec23643_11235_1_111 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_124 ec23643_11235_1_330 (ec23643_11235_1_111 e) ec23643_11235_1_732 (ec23643_11235_1_523 e ec_h0)

private theorem ec23643_11235_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_283 (ec23643_11235_1_752 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)

private theorem ec23643_11235_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)

private theorem ec23643_11235_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_283 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)

private theorem ec23643_11235_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)

private theorem ec23643_11235_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_772 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 ec23643_11235_1_79 ec23643_11235_1_524 :=
  ec23643_11235_1_641 ec23643_11235_1_79 ec23643_11235_1_330 ec23643_11235_1_524 ec23643_11235_1_638

private theorem ec23643_11235_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) ec23643_11235_1_19 ec23643_11235_1_175 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_571 e ec23643_11235_1_19 (ec23643_11235_1_111 e) ec23643_11235_1_175 (ec23643_11235_1_737 e)

private theorem ec23643_11235_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) ec23643_11235_1_89 ec23643_11235_1_525 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_653 e ec23643_11235_1_89 (ec23643_11235_1_393 e) ec23643_11235_1_525 (ec23643_11235_1_657 e)

private theorem ec23643_11235_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) ec23643_11235_1_8 ec23643_11235_1_193 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_567 e ec23643_11235_1_8 (ec23643_11235_1_362 e) ec23643_11235_1_193 (ec23643_11235_1_736 e)

private theorem ec23643_11235_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) ec23643_11235_1_78 ec23643_11235_1_526 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_668 e ec23643_11235_1_78 (ec23643_11235_1_401 e) ec23643_11235_1_526 (ec23643_11235_1_660 e)

private theorem ec23643_11235_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) ec23643_11235_1_85 (ec23643_11235_1_582 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_684 e ec23643_11235_1_85 ec23643_11235_1_330 (ec23643_11235_1_582 e) (ec23643_11235_1_685 e)

private theorem ec23643_11235_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_328 (ec23643_11235_1_779 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)

private theorem ec23643_11235_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_328 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)

private theorem ec23643_11235_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)

private theorem ec23643_11235_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)

private theorem ec23643_11235_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) ec23643_11235_1_4 ec23643_11235_1_176 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_612 e ec23643_11235_1_4 (ec23643_11235_1_336 e) ec23643_11235_1_176 (ec23643_11235_1_750 e)

private theorem ec23643_11235_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) ec23643_11235_1_18 ec23643_11235_1_187 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_616 e ec23643_11235_1_18 (ec23643_11235_1_369 e) ec23643_11235_1_187 (ec23643_11235_1_751 e)

private theorem ec23643_11235_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_9 (ec23643_11235_1_590 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_9 (ec23643_11235_1_520 e d) (ec23643_11235_1_590 e d) (ec23643_11235_1_703 e d)

private theorem ec23643_11235_1_801 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 ec23643_11235_1_38 ec23643_11235_1_348 :=
  ec23643_11235_1_641 ec23643_11235_1_38 ec23643_11235_1_318 ec23643_11235_1_348 ec23643_11235_1_772

private theorem ec23643_11235_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_46 (ec23643_11235_1_610 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_710 e d ec23643_11235_1_46 (ec23643_11235_1_520 e d) (ec23643_11235_1_610 e d) (ec23643_11235_1_712 e d)

private theorem ec23643_11235_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_72 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_606 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348)) (ec23643_11235_1_796 e)

private theorem ec23643_11235_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) ec23643_11235_1_35 ec23643_11235_1_349 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_653 e ec23643_11235_1_35 ec23643_11235_1_318 ec23643_11235_1_349 (ec23643_11235_1_775 e)

private theorem ec23643_11235_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) ec23643_11235_1_42 ec23643_11235_1_347 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_668 e ec23643_11235_1_42 ec23643_11235_1_318 ec23643_11235_1_347 (ec23643_11235_1_777 e)

private theorem ec23643_11235_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_86 (ec23643_11235_1_628 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_725 e d ec23643_11235_1_86 (ec23643_11235_1_520 e d) (ec23643_11235_1_628 e d) (ec23643_11235_1_722 e d)

private theorem ec23643_11235_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 963362762505407623646517600) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 963362762505407623646517600) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_366 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)

private theorem ec23643_11235_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_366 (ec23643_11235_1_807 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)

private theorem ec23643_11235_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 963362762505407623646517600) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 963362762505407623646517600) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_366 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)

private theorem ec23643_11235_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 963362762505407623646517600) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 963362762505407623646517600) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)

private theorem ec23643_11235_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) ec23643_11235_1_39 ec23643_11235_1_457 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_684 e ec23643_11235_1_39 (ec23643_11235_1_362 e) ec23643_11235_1_457 (ec23643_11235_1_780 e)

private theorem ec23643_11235_1_825 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 ec23643_11235_1_20 ec23643_11235_1_204 :=
  ec23643_11235_1_641 ec23643_11235_1_20 ec23643_11235_1_101 ec23643_11235_1_204 ec23643_11235_1_801

private theorem ec23643_11235_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) ec23643_11235_1_16 ec23643_11235_1_183 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_653 e ec23643_11235_1_16 ec23643_11235_1_101 ec23643_11235_1_183 (ec23643_11235_1_805 e)

private theorem ec23643_11235_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) ec23643_11235_1_11 ec23643_11235_1_165 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_668 e ec23643_11235_1_11 ec23643_11235_1_101 ec23643_11235_1_165 (ec23643_11235_1_806 e)

private theorem ec23643_11235_1_829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_123 (nat_lit 1)) :=
  ec23643_11235_1_639 (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec23643_11235_1_825

private theorem ec23643_11235_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) ec23643_11235_1_15 ec23643_11235_1_194 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_684 e ec23643_11235_1_15 ec23643_11235_1_318 ec23643_11235_1_194 (ec23643_11235_1_824 e)

private theorem ec23643_11235_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_26 ec23643_11235_1_180 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_710 e d ec23643_11235_1_26 (ec23643_11235_1_563 e d) ec23643_11235_1_180 (ec23643_11235_1_803 e d)

private theorem ec23643_11235_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_115 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_659 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec23643_11235_1_827 e)

private theorem ec23643_11235_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_148 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_661 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 744491600)) (ec23643_11235_1_828 e)

private theorem ec23643_11235_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_31 (ec23643_11235_1_488 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_725 e d ec23643_11235_1_31 (ec23643_11235_1_465 e d) (ec23643_11235_1_488 e) (ec23643_11235_1_808 e d)

private theorem ec23643_11235_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_129 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_686 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8400)) (ec23643_11235_1_830 e)

private theorem ec23643_11235_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_266 (ec23643_11235_1_744 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_266 (ec23643_11235_1_291 d) (ec23643_11235_1_744 e d) (ec23643_11235_1_756 e d)

private theorem ec23643_11235_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) (ec23643_11235_1_291 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283 ec23643_11235_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_760 e d ec23643_11235_1_266 (ec23643_11235_1_291 d) (ec23643_11235_1_744 e d) (ec23643_11235_1_756 e d)

private theorem ec23643_11235_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_139 ec23643_11235_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_721 e d ec23643_11235_1_1 ec23643_11235_1_63 (ec23643_11235_1_430 e) (ec23643_11235_1_834 e d)

private theorem ec23643_11235_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_1 (ec23643_11235_1_430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_725 e d ec23643_11235_1_1 ec23643_11235_1_63 (ec23643_11235_1_430 e) (ec23643_11235_1_834 e d)

private theorem ec23643_11235_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_309 (ec23643_11235_1_754 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_309 (ec23643_11235_1_476 e) (ec23643_11235_1_754 e) (ec23643_11235_1_782 e)

private theorem ec23643_11235_1_841 :
    @LT.lt Real Real.instLT ec23643_11235_1_344 ec23643_11235_1_108 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 (Nat.add ec23643_11235_1_163 ec23643_11235_1_135) ec23643_11235_1_344 ec23643_11235_1_108 (Nat.mul (nat_lit 10) ec23643_11235_1_147) (Nat.mul (nat_lit 7) ec23643_11235_1_77) (ec23643_11235_1_495 ec23643_11235_1_318 ec23643_11235_1_147 (nat_lit 10) (ec23643_11235_1_493 ec23643_11235_1_25 ec23643_11235_1_318 ec23643_11235_1_172 ec23643_11235_1_492)) (ec23643_11235_1_500 ec23643_11235_1_63 ec23643_11235_1_77 (nat_lit 7) (ec23643_11235_1_491 (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_11235_1_697)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_11235_1_490 ec23643_11235_1_346 ec23643_11235_1_112 ec23643_11235_1_163 ec23643_11235_1_135 (ec23643_11235_1_500 ec23643_11235_1_318 ec23643_11235_1_119 (nat_lit 100) (ec23643_11235_1_491 ec23643_11235_1_25 ec23643_11235_1_318 ec23643_11235_1_172 ec23643_11235_1_492)) (ec23643_11235_1_495 ec23643_11235_1_63 ec23643_11235_1_82 (nat_lit 70) (ec23643_11235_1_493 (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_11235_1_697)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec23643_11235_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_223 (ec23643_11235_1_739 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_223 (ec23643_11235_1_29 d) (ec23643_11235_1_739 e d) (ec23643_11235_1_836 e d)

private theorem ec23643_11235_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_333 (ec23643_11235_1_800 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_333 (ec23643_11235_1_339 e) (ec23643_11235_1_800 e d) (ec23643_11235_1_811 e d)

private theorem ec23643_11235_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_281 (ec23643_11235_1_749 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_281 ec23643_11235_1_308 (ec23643_11235_1_749 e) (ec23643_11235_1_840 e)

private theorem ec23643_11235_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_202 (ec23643_11235_1_720 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_202 (ec23643_11235_1_369 e) (ec23643_11235_1_720 e d) (ec23643_11235_1_842 e d)

private theorem ec23643_11235_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_114 (ec23643_11235_1_688 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_114 (ec23643_11235_1_401 e) (ec23643_11235_1_688 e d) (ec23643_11235_1_845 e d)

private theorem ec23643_11235_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_256 (ec23643_11235_1_735 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_256 ec23643_11235_1_330 (ec23643_11235_1_735 e) (ec23643_11235_1_844 e)

private theorem ec23643_11235_1_848 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_291 d) :=
  fun (d : Nat) ↦ ec23643_11235_1_138 (ec23643_11235_1_494 d) (Nat.add ec23643_11235_1_249 ec23643_11235_1_502) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_291 d) (nat_lit 0) ec23643_11235_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_11235_1_532 d)) (ec23643_11235_1_536 d ec23643_11235_1_46 (ec23643_11235_1_291 d) (ec23643_11235_1_313 d) (ec23643_11235_1_531 d)) (nat_lit 0) ((by decide +kernel)) (ec23643_11235_1_543 d ec23643_11235_1_249 ec23643_11235_1_502 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_532 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_29 d) (nat_lit 0) ec23643_11235_1_166 (ec23643_11235_1_540 d) (ec23643_11235_1_530 d ec23643_11235_1_26 (ec23643_11235_1_29 d) ec23643_11235_1_180 (ec23643_11235_1_716 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec23643_11235_1_543 d ec23643_11235_1_206 ec23643_11235_1_451 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_532 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_134 (ec23643_11235_1_540 d) (ec23643_11235_1_530 d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_11235_1_746 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_11235_1_532 d) (ec23643_11235_1_184 d) (ec23643_11235_1_291 d) ec23643_11235_1_323 ec23643_11235_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec23643_11235_1_532 d) (ec23643_11235_1_29 d) ec23643_11235_1_63 ec23643_11235_1_191 ec23643_11235_1_140 (ec23643_11235_1_536 d ec23643_11235_1_26 (ec23643_11235_1_29 d) ec23643_11235_1_180 (ec23643_11235_1_716 d)) (ec23643_11235_1_536 d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_11235_1_746 d))) (ec23643_11235_1_530 d ec23643_11235_1_46 (ec23643_11235_1_291 d) (ec23643_11235_1_313 d) (ec23643_11235_1_531 d)) (ec23643_11235_1_205 d))))

private theorem ec23643_11235_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_326 (ec23643_11235_1_798 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_326 (ec23643_11235_1_57 d) (ec23643_11235_1_798 e d) (ec23643_11235_1_843 e d)

private theorem ec23643_11235_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_66 (ec23643_11235_1_623 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_66 (ec23643_11235_1_306 d) (ec23643_11235_1_623 e d) (ec23643_11235_1_846 e d)

private theorem ec23643_11235_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_245 (ec23643_11235_1_708 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_245 (ec23643_11235_1_357 e) (ec23643_11235_1_708 e) (ec23643_11235_1_847 e)

private theorem ec23643_11235_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec23643_11235_1_99 (ec23643_11235_1_357 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) (Nat.add ec23643_11235_1_371 ec23643_11235_1_373) ec23643_11235_1_99 (ec23643_11235_1_357 e) (Nat.mul (nat_lit 300) ec23643_11235_1_142) (ec23643_11235_1_97 ec23643_11235_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_570 e) ec23643_11235_1_63 ec23643_11235_1_142 (nat_lit 300) (ec23643_11235_1_574 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_11235_1_773 e))) (ec23643_11235_1_565 e ec23643_11235_1_50 (ec23643_11235_1_357 e) (ec23643_11235_1_352 e) (ec23643_11235_1_568 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_570 e) ec23643_11235_1_371 ec23643_11235_1_373 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_570 e) ec23643_11235_1_334 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_570 e) ec23643_11235_1_102 (ec23643_11235_1_111 e) ec23643_11235_1_188 ec23643_11235_1_164 (ec23643_11235_1_576 e ec23643_11235_1_63 ec23643_11235_1_149 (nat_lit 100) (ec23643_11235_1_565 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_11235_1_773 e))) (ec23643_11235_1_574 e ec23643_11235_1_19 (ec23643_11235_1_111 e) ec23643_11235_1_175 (ec23643_11235_1_737 e)) (ec23643_11235_1_755 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_11235_1_570 e) (ec23643_11235_1_154 e) (ec23643_11235_1_357 e) ec23643_11235_1_217 ec23643_11235_1_224 (ec23643_11235_1_576 e (ec23643_11235_1_111 e) ec23643_11235_1_207 (nat_lit 3) (ec23643_11235_1_565 e ec23643_11235_1_19 (ec23643_11235_1_111 e) ec23643_11235_1_175 (ec23643_11235_1_737 e))) (ec23643_11235_1_574 e ec23643_11235_1_50 (ec23643_11235_1_357 e) (ec23643_11235_1_352 e) (ec23643_11235_1_568 e)) (ec23643_11235_1_295 e)))

private theorem ec23643_11235_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_51 (ec23643_11235_1_586 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_51 ec23643_11235_1_101 (ec23643_11235_1_586 e d) (ec23643_11235_1_850 e d)

private theorem ec23643_11235_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_6 ec23643_11235_1_169 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_6 (ec23643_11235_1_528 e d) ec23643_11235_1_169 (ec23643_11235_1_853 e d)

private theorem ec23643_11235_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_171 (ec23643_11235_1_671 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_171 (ec23643_11235_1_393 e) (ec23643_11235_1_671 e) (ec23643_11235_1_851 e)

private theorem ec23643_11235_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (ec23643_11235_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_366 ec23643_11235_1_307) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_810 e d ec23643_11235_1_307 (ec23643_11235_1_464 e) (ec23643_11235_1_781 e d) (ec23643_11235_1_849 e d)

private theorem ec23643_11235_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_307 (ec23643_11235_1_781 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_307 (ec23643_11235_1_464 e) (ec23643_11235_1_781 e d) (ec23643_11235_1_849 e d)

private theorem ec23643_11235_1_858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_760 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700135440)) (ec23643_11235_1_854 e d)

private theorem ec23643_11235_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_146 (ec23643_11235_1_619 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_146 (ec23643_11235_1_111 e) (ec23643_11235_1_619 e) (ec23643_11235_1_855 e)

private theorem ec23643_11235_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) (ec23643_11235_1_111 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328 ec23643_11235_1_146) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_786 e ec23643_11235_1_146 (ec23643_11235_1_111 e) (ec23643_11235_1_619 e) (ec23643_11235_1_855 e)

private theorem ec23643_11235_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_289 (ec23643_11235_1_763 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_289 (ec23643_11235_1_484 e) (ec23643_11235_1_763 e d) (ec23643_11235_1_857 e d)

private theorem ec23643_11235_1_862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_87 ec23643_11235_1_505 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_87 (ec23643_11235_1_362 e) ec23643_11235_1_505 (ec23643_11235_1_859 e)

private theorem ec23643_11235_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) ec23643_11235_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328 ec23643_11235_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_786 e ec23643_11235_1_34 ec23643_11235_1_318 ec23643_11235_1_315 (ec23643_11235_1_862 e)

private theorem ec23643_11235_1_864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_34 ec23643_11235_1_315 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_34 ec23643_11235_1_318 ec23643_11235_1_315 (ec23643_11235_1_862 e)

private theorem ec23643_11235_1_865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_254 (ec23643_11235_1_748 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_254 (ec23643_11235_1_369 e) (ec23643_11235_1_748 e d) (ec23643_11235_1_861 e d)

private theorem ec23643_11235_1_866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_7 ec23643_11235_1_189 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_7 ec23643_11235_1_28 ec23643_11235_1_189 (ec23643_11235_1_864 e)

private theorem ec23643_11235_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_786 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47600)) (ec23643_11235_1_866 e)

private theorem ec23643_11235_1_868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_246 (ec23643_11235_1_738 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_246 ec23643_11235_1_314 (ec23643_11235_1_738 e d) (ec23643_11235_1_865 e d)

private theorem ec23643_11235_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_186 (ec23643_11235_1_719 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_186 ec23643_11235_1_318 (ec23643_11235_1_719 e d) (ec23643_11235_1_868 e d)

private theorem ec23643_11235_1_870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_118 (ec23643_11235_1_691 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_118 (ec23643_11235_1_401 e) (ec23643_11235_1_691 e d) (ec23643_11235_1_869 e d)

private theorem ec23643_11235_1_871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_84 (ec23643_11235_1_624 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_84 (ec23643_11235_1_306 d) (ec23643_11235_1_624 e d) (ec23643_11235_1_870 e d)

private theorem ec23643_11235_1_872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_37 (ec23643_11235_1_591 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_37 ec23643_11235_1_101 (ec23643_11235_1_591 e d) (ec23643_11235_1_871 e d)

private theorem ec23643_11235_1_873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_12 ec23643_11235_1_198 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_12 (ec23643_11235_1_528 e d) ec23643_11235_1_198 (ec23643_11235_1_872 e d)

private theorem ec23643_11235_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_366 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_810 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 963362762505407623646517600)) (ec23643_11235_1_873 e d)

private theorem ec23643_11235_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_11235_1_369 e) ec23643_11235_1_116 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) (Nat.add ec23643_11235_1_360 ec23643_11235_1_367) (ec23643_11235_1_369 e) ec23643_11235_1_116 (ec23643_11235_1_103 ec23643_11235_1_18) ec23643_11235_1_174 (ec23643_11235_1_615 e ec23643_11235_1_18 (ec23643_11235_1_369 e) ec23643_11235_1_187 (ec23643_11235_1_751 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_11235_1_613 e) ec23643_11235_1_106 ec23643_11235_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_613 e) ec23643_11235_1_63 ec23643_11235_1_137 (nat_lit 18612224) (ec23643_11235_1_615 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448904)) (ec23643_11235_1_797 e)))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_613 e) ec23643_11235_1_360 ec23643_11235_1_367 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_613 e) ec23643_11235_1_106 (ec23643_11235_1_336 e) ec23643_11235_1_179 ec23643_11235_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_613 e) ec23643_11235_1_63 ec23643_11235_1_121 (nat_lit 18612224) (ec23643_11235_1_618 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448904)) (ec23643_11235_1_797 e))) (ec23643_11235_1_615 e ec23643_11235_1_33 (ec23643_11235_1_336 e) (ec23643_11235_1_485 e) (ec23643_11235_1_617 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) (Nat.add ec23643_11235_1_392 ec23643_11235_1_471) ec23643_11235_1_106 (ec23643_11235_1_336 e) (Nat.mul (nat_lit 18612224) ec23643_11235_1_132) (ec23643_11235_1_96 ec23643_11235_1_4) (ec23643_11235_1_648 e (nat_lit 18612224) (ec23643_11235_1_804 e)) (ec23643_11235_1_609 e ec23643_11235_1_4 (ec23643_11235_1_336 e) ec23643_11235_1_176 (ec23643_11235_1_750 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_608 e) ec23643_11235_1_392 ec23643_11235_1_471 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_608 e) ec23643_11235_1_356 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_608 e) ec23643_11235_1_99 (ec23643_11235_1_357 e) ec23643_11235_1_192 ec23643_11235_1_215 (ec23643_11235_1_614 e ec23643_11235_1_63 ec23643_11235_1_113 (nat_lit 300) (ec23643_11235_1_609 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348)) (ec23643_11235_1_796 e))) (ec23643_11235_1_606 e ec23643_11235_1_36 (ec23643_11235_1_357 e) (ec23643_11235_1_470 e) (ec23643_11235_1_607 e)) (ec23643_11235_1_852 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_608 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_11235_1_357 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_336 e) ec23643_11235_1_95) ec23643_11235_1_252 ec23643_11235_1_337 (ec23643_11235_1_614 e (ec23643_11235_1_357 e) ec23643_11235_1_231 (nat_lit 65536) (ec23643_11235_1_609 e ec23643_11235_1_36 (ec23643_11235_1_357 e) (ec23643_11235_1_470 e) (ec23643_11235_1_607 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_608 e) (ec23643_11235_1_336 e) ec23643_11235_1_95 ec23643_11235_1_173 ec23643_11235_1_199 (ec23643_11235_1_606 e ec23643_11235_1_4 (ec23643_11235_1_336 e) ec23643_11235_1_176 (ec23643_11235_1_750 e)) (ec23643_11235_1_648 e (nat_lit 1048576) (ec23643_11235_1_804 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec23643_11235_1_336 e)).2.1 ((ec23643_11235_1_275 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23643_11235_1_22 e)).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_11235_1_613 e) (ec23643_11235_1_369 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_11235_1_336 e)) ec23643_11235_1_195 ec23643_11235_1_222 (ec23643_11235_1_618 e ec23643_11235_1_18 (ec23643_11235_1_369 e) ec23643_11235_1_187 (ec23643_11235_1_751 e)) (ec23643_11235_1_618 e ec23643_11235_1_33 (ec23643_11235_1_336 e) (ec23643_11235_1_485 e) (ec23643_11235_1_617 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec23643_11235_1_336 e))))

private theorem ec23643_11235_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec23643_11235_1_393 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_476 e) ec23643_11235_1_345) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_432 ec23643_11235_1_595) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_793 e (ec23643_11235_1_393 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_476 e) ec23643_11235_1_345) ec23643_11235_1_432 ec23643_11235_1_595 (ec23643_11235_1_783 e ec23643_11235_1_171 (ec23643_11235_1_393 e) (ec23643_11235_1_671 e) (ec23643_11235_1_851 e)) (ec23643_11235_1_791 e (ec23643_11235_1_476 e) ec23643_11235_1_345 ec23643_11235_1_479 ec23643_11235_1_403 (ec23643_11235_1_786 e ec23643_11235_1_309 (ec23643_11235_1_476 e) (ec23643_11235_1_754 e) (ec23643_11235_1_782 e)) (ec23643_11235_1_790 e ec23643_11235_1_318 ec23643_11235_1_383 (nat_lit 8) (ec23643_11235_1_863 e)))

private theorem ec23643_11235_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.mul (Nat.succ (nat_lit 99)) ec23643_11235_1_537) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_788 e ec23643_11235_1_537 Bool.false (nat_lit 99) (ec23643_11235_1_795 e ec23643_11235_1_28 ec23643_11235_1_318 ec23643_11235_1_358 ec23643_11235_1_383 (ec23643_11235_1_783 e ec23643_11235_1_7 ec23643_11235_1_28 ec23643_11235_1_189 (ec23643_11235_1_864 e)) (ec23643_11235_1_863 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec23643_11235_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) (Nat.add ec23643_11235_1_120 ec23643_11235_1_141) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_516 e (ec23643_11235_1_369 e) ec23643_11235_1_116 ec23643_11235_1_120 ec23643_11235_1_141 (ec23643_11235_1_510 e ec23643_11235_1_13 (ec23643_11235_1_369 e) ec23643_11235_1_185 (ec23643_11235_1_511 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_508 e) ec23643_11235_1_63 ec23643_11235_1_70 (nat_lit 18612224) (ec23643_11235_1_510 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448900)) (ec23643_11235_1_706 e))) (ec23643_11235_1_875 e ec_h0)

private theorem ec23643_11235_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) ec23643_11235_1_314 ec23643_11235_1_473 → @LT.lt Real Real.instLT ec23643_11235_1_98 ec23643_11235_1_314 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_398 ec23643_11235_1_473) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_819 e d ec23643_11235_1_98 ec23643_11235_1_314 ec23643_11235_1_398 ec23643_11235_1_473 (ec23643_11235_1_822 e d ec23643_11235_1_63 ec23643_11235_1_376 (nat_lit 18446744073709551616) (ec23643_11235_1_812 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 963362762505407623646517600)) (ec23643_11235_1_873 e d)))

private theorem ec23643_11235_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (Nat.add (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec23643_11235_1_498) (ec23643_11235_1_370 ec23643_11235_1_254))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) s → @LE.le Real Real.instLE (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) (ec23643_11235_1_370 ec23643_11235_1_254) (Nat.mul (nat_lit 256) ec23643_11235_1_498) (ec23643_11235_1_812 e d ec23643_11235_1_254 (ec23643_11235_1_369 e) (ec23643_11235_1_748 e d) (ec23643_11235_1_861 e d)) (ec23643_11235_1_822 e d (ec23643_11235_1_464 e) ec23643_11235_1_498 (nat_lit 256) (ec23643_11235_1_812 e d ec23643_11235_1_307 (ec23643_11235_1_464 e) (ec23643_11235_1_781 e d) (ec23643_11235_1_849 e d)))

private theorem ec23643_11235_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (Nat.add (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (Nat.mul (nat_lit 256) ec23643_11235_1_498) (ec23643_11235_1_370 ec23643_11235_1_254))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) s → @LE.le Real Real.instLE (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_880 e d (nat_lit 99)

private theorem ec23643_11235_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) s → @LE.le Real Real.instLE (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_881 e d ((by decide +kernel))

private theorem ec23643_11235_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) Bool.true → @LE.le Real Real.instLE (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_882 e d Bool.true

private theorem ec23643_11235_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) ec23643_11235_1_213 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) (Nat.add ec23643_11235_1_311 ec23643_11235_1_213) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_508 e) ec23643_11235_1_311 ec23643_11235_1_213 Bool.true Bool.true (ec23643_11235_1_878 e ec_h0)

private theorem ec23643_11235_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_386 ec23643_11235_1_544) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_767 e d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_11235_1_306 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_291 d) ec23643_11235_1_95) ec23643_11235_1_386 ec23643_11235_1_544 (ec23643_11235_1_764 e d (ec23643_11235_1_306 d) ec23643_11235_1_368 (nat_lit 65536) (ec23643_11235_1_759 e d ec23643_11235_1_66 (ec23643_11235_1_306 d) (ec23643_11235_1_623 e d) (ec23643_11235_1_846 e d))) (ec23643_11235_1_766 e d (ec23643_11235_1_291 d) ec23643_11235_1_95 ec23643_11235_1_437 ec23643_11235_1_324 (ec23643_11235_1_837 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_761 e d) ec23643_11235_1_63 ec23643_11235_1_310 (nat_lit 1048576) (ec23643_11235_1_858 e d))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec23643_11235_1_291 d)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_291 d) (ec23643_11235_1_848 d)))

private theorem ec23643_11235_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ (nat_lit 240840690626351905898495929)) ec23643_11235_1_407) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_821 e d ec23643_11235_1_407 Bool.true (nat_lit 240840690626351905898495929) (ec23643_11235_1_819 e d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_381 (ec23643_11235_1_823 e d) (ec23643_11235_1_874 e d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec23643_11235_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) (Nat.add ec23643_11235_1_311 ec23643_11235_1_213) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_884 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_508 e) ec23643_11235_1_125 Bool.true (nat_lit 18612223) (ec23643_11235_1_516 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_508 e)) (ec23643_11235_1_512 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448900)) (ec23643_11235_1_706 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec23643_11235_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_743 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_548 ec23643_11235_1_743) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_548 ec23643_11235_1_743 Bool.false Bool.false (ec23643_11235_1_877 e)

private theorem ec23643_11235_1_889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_11235_1_346 ec23643_11235_1_112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_396 ec23643_11235_1_361) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_787 e ec23643_11235_1_346 ec23643_11235_1_112 ec23643_11235_1_396 ec23643_11235_1_361 (ec23643_11235_1_792 e ec23643_11235_1_318 ec23643_11235_1_378 (nat_lit 100) (ec23643_11235_1_783 e ec23643_11235_1_34 ec23643_11235_1_318 ec23643_11235_1_315 (ec23643_11235_1_862 e))) (ec23643_11235_1_790 e ec23643_11235_1_63 ec23643_11235_1_335 (nat_lit 70) (ec23643_11235_1_867 e))

private theorem ec23643_11235_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_396 ec23643_11235_1_361) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_889 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec23643_11235_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_11235_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_362 e) ec23643_11235_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_480 ec23643_11235_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_795 e (ec23643_11235_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_362 e) ec23643_11235_1_28) ec23643_11235_1_480 ec23643_11235_1_545 (ec23643_11235_1_783 e ec23643_11235_1_309 (ec23643_11235_1_476 e) (ec23643_11235_1_754 e) (ec23643_11235_1_782 e)) (ec23643_11235_1_791 e (ec23643_11235_1_362 e) ec23643_11235_1_28 ec23643_11235_1_409 ec23643_11235_1_365 (ec23643_11235_1_786 e ec23643_11235_1_87 (ec23643_11235_1_362 e) ec23643_11235_1_505 (ec23643_11235_1_859 e)) (ec23643_11235_1_786 e ec23643_11235_1_7 ec23643_11235_1_28 ec23643_11235_1_189 (ec23643_11235_1_864 e)))

private theorem ec23643_11235_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_384 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) (Nat.add ec23643_11235_1_311 ec23643_11235_1_213) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_384 e) (nat_lit 0) ec23643_11235_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_11235_1_508 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_11235_1_508 e) (ec23643_11235_1_369 e) ec23643_11235_1_131 (ec23643_11235_1_512 e ec23643_11235_1_13 (ec23643_11235_1_369 e) ec23643_11235_1_185 (ec23643_11235_1_511 e))) (nat_lit 0) ((by decide +kernel)) (ec23643_11235_1_887 e ec_h0)

private theorem ec23643_11235_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_480 ec23643_11235_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_891 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_11235_1_464 e) (ec23643_11235_1_339 e) Bool.false (nat_lit 2) (nat_lit 1) (ec23643_11235_1_461 e) ((by decide +kernel))).1 (ec23643_11235_1_581 e ec_h0))

private theorem ec23643_11235_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec23643_11235_1_369 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec23643_11235_1_63)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec23643_11235_1_369 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec23643_11235_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_48 (nat_lit 64) (ec23643_11235_1_369 e) ec23643_11235_1_63 (ec23643_11235_1_892 e ec_h0)

private theorem ec23643_11235_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_287 ec23643_11235_1_228) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_679 e (ec23643_11235_1_401 e) ec23643_11235_1_116 ec23643_11235_1_287 ec23643_11235_1_228 (ec23643_11235_1_667 e ec23643_11235_1_78 (ec23643_11235_1_401 e) ec23643_11235_1_526 (ec23643_11235_1_660 e)) (ec23643_11235_1_676 e ec23643_11235_1_63 ec23643_11235_1_170 (nat_lit 18612224) (ec23643_11235_1_667 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 744491600)) (ec23643_11235_1_828 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) ec23643_11235_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) (ec23643_11235_1_388 e)) (ec23643_11235_1_875 e ec_h0))

private theorem ec23643_11235_1_896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec23643_11235_1_369 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec23643_11235_1_464 e))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec23643_11235_1_369 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_48 (nat_lit 8) (ec23643_11235_1_369 e) (ec23643_11235_1_464 e) (ec23643_11235_1_892 e ec_h0)

private theorem ec23643_11235_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.add ec23643_11235_1_579 ec23643_11235_1_509) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_694 e ec23643_11235_1_579 ec23643_11235_1_509 Bool.true Bool.true (ec23643_11235_1_694 e ec23643_11235_1_441 ec23643_11235_1_428 Bool.false Bool.true (ec23643_11235_1_692 e ec23643_11235_1_414 Bool.false (nat_lit 9) (ec23643_11235_1_690 e ec23643_11235_1_330 ec23643_11235_1_102 ec23643_11235_1_293 ec23643_11235_1_240 (ec23643_11235_1_683 e ec23643_11235_1_85 ec23643_11235_1_330 (ec23643_11235_1_582 e) (ec23643_11235_1_685 e)) (ec23643_11235_1_700 e (nat_lit 100) (ec23643_11235_1_835 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec23643_11235_1_330 ec23643_11235_1_308 ec23643_11235_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec23643_11235_1_330 ec23643_11235_1_308 ec23643_11235_1_316) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec23643_11235_1_308 ec23643_11235_1_102 ec23643_11235_1_426)))) (ec23643_11235_1_692 e ec23643_11235_1_406 Bool.true (nat_lit 7) (ec23643_11235_1_695 e ec23643_11235_1_344 ec23643_11235_1_108 ec23643_11235_1_259 ec23643_11235_1_220 (ec23643_11235_1_689 e ec23643_11235_1_318 ec23643_11235_1_250 (nat_lit 10) (ec23643_11235_1_683 e ec23643_11235_1_15 ec23643_11235_1_318 ec23643_11235_1_194 (ec23643_11235_1_824 e))) (ec23643_11235_1_700 e (nat_lit 7) (ec23643_11235_1_835 e)) ec23643_11235_1_841))) (ec23643_11235_1_694 e ec23643_11235_1_431 ec23643_11235_1_273 Bool.false Bool.true (ec23643_11235_1_692 e ec23643_11235_1_402 Bool.false (nat_lit 9) (ec23643_11235_1_690 e ec23643_11235_1_92 (ec23643_11235_1_362 e) ec23643_11235_1_243 ec23643_11235_1_264 (ec23643_11235_1_689 e ec23643_11235_1_63 ec23643_11235_1_181 (nat_lit 200) (ec23643_11235_1_683 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8400)) (ec23643_11235_1_830 e))) (ec23643_11235_1_686 e ec23643_11235_1_39 (ec23643_11235_1_362 e) ec23643_11235_1_457 (ec23643_11235_1_780 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) (Nat.add ec23643_11235_1_394 ec23643_11235_1_374) ec23643_11235_1_92 (ec23643_11235_1_362 e) (Nat.mul (nat_lit 200) ec23643_11235_1_127) (ec23643_11235_1_107 ec23643_11235_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_566 e) ec23643_11235_1_63 ec23643_11235_1_127 (nat_lit 200) (ec23643_11235_1_572 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_11235_1_776 e))) (ec23643_11235_1_573 e ec23643_11235_1_8 (ec23643_11235_1_362 e) ec23643_11235_1_193 (ec23643_11235_1_736 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_566 e) ec23643_11235_1_394 ec23643_11235_1_374 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_566 e) ec23643_11235_1_363 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_566 e) ec23643_11235_1_102 (ec23643_11235_1_111 e) ec23643_11235_1_178 ec23643_11235_1_221 (ec23643_11235_1_577 e ec23643_11235_1_63 ec23643_11235_1_143 (nat_lit 100) (ec23643_11235_1_573 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_11235_1_776 e))) (ec23643_11235_1_572 e ec23643_11235_1_49 (ec23643_11235_1_111 e) (ec23643_11235_1_483 e) (ec23643_11235_1_569 e)) (ec23643_11235_1_755 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_11235_1_566 e) (ec23643_11235_1_159 e) (ec23643_11235_1_362 e) ec23643_11235_1_253 ec23643_11235_1_201 (ec23643_11235_1_577 e (ec23643_11235_1_111 e) ec23643_11235_1_225 (nat_lit 2) (ec23643_11235_1_573 e ec23643_11235_1_49 (ec23643_11235_1_111 e) (ec23643_11235_1_483 e) (ec23643_11235_1_569 e))) (ec23643_11235_1_572 e ec23643_11235_1_8 (ec23643_11235_1_362 e) ec23643_11235_1_193 (ec23643_11235_1_736 e)) (ec23643_11235_1_296 e)))))) (ec23643_11235_1_692 e ec23643_11235_1_239 Bool.true (nat_lit 943) (ec23643_11235_1_695 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_687 e)) (ec23643_11235_1_835 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))

private theorem ec23643_11235_1_898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_429 (ec23643_11235_1_393 e) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_384 e) ec23643_11235_1_98 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_384 e) ec23643_11235_1_98) (ec23643_11235_1_393 e) ec23643_11235_1_429 (ec23643_11235_1_894 e ec_h0)

private theorem ec23643_11235_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) ec23643_11235_1_456 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_427 ec23643_11235_1_456) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d ec23643_11235_1_427 ec23643_11235_1_456 Bool.true Bool.false (ec23643_11235_1_886 e d)

private theorem ec23643_11235_1_900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.mul (Nat.succ (nat_lit 9)) ec23643_11235_1_423) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_678 e ec23643_11235_1_423 Bool.true (nat_lit 9) (ec23643_11235_1_895 e ec_h0)

private theorem ec23643_11235_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.mul (Nat.succ (nat_lit 8)) ec23643_11235_1_546) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_788 e ec23643_11235_1_546 Bool.true (nat_lit 8) (ec23643_11235_1_890 e)

private theorem ec23643_11235_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) ec23643_11235_1_443 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_445 ec23643_11235_1_443) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_673 e ec23643_11235_1_445 ec23643_11235_1_443 Bool.true Bool.true (ec23643_11235_1_900 e ec_h0)

private theorem ec23643_11235_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_429 (ec23643_11235_1_393 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) (Nat.add ec23643_11235_1_534 ec23643_11235_1_522) ec23643_11235_1_429 (ec23643_11235_1_393 e) (Nat.add ec23643_11235_1_234 ec23643_11235_1_290) (ec23643_11235_1_158 ec23643_11235_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_655 e) ec23643_11235_1_101 ec23643_11235_1_342 ec23643_11235_1_234 ec23643_11235_1_290 (ec23643_11235_1_659 e ec23643_11235_1_16 ec23643_11235_1_101 ec23643_11235_1_183 (ec23643_11235_1_805 e)) (ec23643_11235_1_663 e ec23643_11235_1_318 ec23643_11235_1_270 (nat_lit 64) (ec23643_11235_1_659 e ec23643_11235_1_35 ec23643_11235_1_318 ec23643_11235_1_349 (ec23643_11235_1_775 e)))) (ec23643_11235_1_656 e ec23643_11235_1_89 (ec23643_11235_1_393 e) ec23643_11235_1_525 (ec23643_11235_1_657 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_11235_1_665 e ec23643_11235_1_534 ec23643_11235_1_522 Bool.true Bool.true (ec23643_11235_1_665 e ec23643_11235_1_303 ec23643_11235_1_448 Bool.false Bool.true (ec23643_11235_1_664 e ec23643_11235_1_269 Bool.false (nat_lit 9) (ec23643_11235_1_666 e ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_237 (nat_lit 0) (ec23643_11235_1_656 e ec23643_11235_1_16 ec23643_11235_1_101 ec23643_11235_1_183 (ec23643_11235_1_805 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_11235_1_655 e)) ec23643_11235_1_211)) (ec23643_11235_1_664 e ec23643_11235_1_424 Bool.true (nat_lit 63) (ec23643_11235_1_670 e ec23643_11235_1_344 ec23643_11235_1_108 ec23643_11235_1_280 ec23643_11235_1_235 (ec23643_11235_1_672 e ec23643_11235_1_318 ec23643_11235_1_251 (nat_lit 10) (ec23643_11235_1_656 e ec23643_11235_1_35 ec23643_11235_1_318 ec23643_11235_1_349 (ec23643_11235_1_775 e))) (ec23643_11235_1_663 e ec23643_11235_1_63 ec23643_11235_1_168 (nat_lit 7) (ec23643_11235_1_832 e)) ec23643_11235_1_841))) (ec23643_11235_1_665 e ec23643_11235_1_446 ec23643_11235_1_271 Bool.false Bool.true (ec23643_11235_1_664 e ec23643_11235_1_415 Bool.false (nat_lit 9) (ec23643_11235_1_666 e ec23643_11235_1_99 (ec23643_11235_1_393 e) ec23643_11235_1_229 ec23643_11235_1_288 (ec23643_11235_1_672 e ec23643_11235_1_63 ec23643_11235_1_177 (nat_lit 300) (ec23643_11235_1_656 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec23643_11235_1_827 e))) (ec23643_11235_1_659 e ec23643_11235_1_89 (ec23643_11235_1_393 e) ec23643_11235_1_525 (ec23643_11235_1_657 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec23643_11235_1_99 (ec23643_11235_1_357 e) (ec23643_11235_1_393 e) (ec23643_11235_1_852 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec23643_11235_1_393 e) (ec23643_11235_1_357 e) (ec23643_11235_1_354 e))))) (ec23643_11235_1_664 e ec23643_11235_1_247 Bool.true (nat_lit 2551) (ec23643_11235_1_670 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_655 e)) (ec23643_11235_1_832 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec23643_11235_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.mul (Nat.succ (nat_lit 99)) ec23643_11235_1_649) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_788 e ec23643_11235_1_649 Bool.false (nat_lit 99) (ec23643_11235_1_893 e ec_h0)

private theorem ec23643_11235_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_627 ec23643_11235_1_553) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_769 e d ec23643_11235_1_627 ec23643_11235_1_553 Bool.false Bool.false (ec23643_11235_1_768 e d ec23643_11235_1_625 Bool.false (nat_lit 1) (ec23643_11235_1_765 e d (ec23643_11235_1_291 d) (ec23643_11235_1_184 d) ec23643_11235_1_438 ec23643_11235_1_519 (ec23643_11235_1_759 e d ec23643_11235_1_266 (ec23643_11235_1_291 d) (ec23643_11235_1_744 e d) (ec23643_11235_1_756 e d)) (ec23643_11235_1_766 e d (ec23643_11235_1_29 d) ec23643_11235_1_63 ec23643_11235_1_420 ec23643_11235_1_310 (ec23643_11235_1_760 e d ec23643_11235_1_223 (ec23643_11235_1_29 d) (ec23643_11235_1_739 e d) (ec23643_11235_1_836 e d)) (ec23643_11235_1_858 e d)) (ec23643_11235_1_205 d))) (ec23643_11235_1_768 e d ec23643_11235_1_550 Bool.false (nat_lit 65535) (ec23643_11235_1_765 e d (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) ec23643_11235_1_377 ec23643_11235_1_405 (ec23643_11235_1_759 e d ec23643_11235_1_114 (ec23643_11235_1_401 e) (ec23643_11235_1_688 e d) (ec23643_11235_1_845 e d)) (ec23643_11235_1_760 e d ec23643_11235_1_202 (ec23643_11235_1_369 e) (ec23643_11235_1_720 e d) (ec23643_11235_1_842 e d)) (ec23643_11235_1_388 e)))

private theorem ec23643_11235_1_906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_551 ec23643_11235_1_718) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_551 ec23643_11235_1_718 Bool.true Bool.false (ec23643_11235_1_901 e)

private theorem ec23643_11235_1_907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_682 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_652 ec23643_11235_1_682) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_794 e ec23643_11235_1_652 ec23643_11235_1_682 Bool.false Bool.false (ec23643_11235_1_904 e ec_h0)

private theorem ec23643_11235_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Real (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_454 ec23643_11235_1_481) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_815 e d (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) ec23643_11235_1_454 ec23643_11235_1_481 (ec23643_11235_1_812 e d ec23643_11235_1_118 (ec23643_11235_1_401 e) (ec23643_11235_1_691 e d) (ec23643_11235_1_869 e d)) (ec23643_11235_1_810 e d ec23643_11235_1_254 (ec23643_11235_1_369 e) (ec23643_11235_1_748 e d) (ec23643_11235_1_861 e d))

private theorem ec23643_11235_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_454 ec23643_11235_1_481) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_908 e d (ec23643_11235_1_388 e)

private theorem ec23643_11235_1_910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ (nat_lit 99)) ec23643_11235_1_603) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_821 e d ec23643_11235_1_603 Bool.false (nat_lit 99) (ec23643_11235_1_909 e d)

private theorem ec23643_11235_1_911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_605 ec23643_11235_1_580) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_605 ec23643_11235_1_580 Bool.false Bool.false (ec23643_11235_1_788 e ec23643_11235_1_602 Bool.false (nat_lit 99) (ec23643_11235_1_789 e ec23643_11235_1_308 ec23643_11235_1_330 ec23643_11235_1_472 ec23643_11235_1_460 (ec23643_11235_1_783 e ec23643_11235_1_281 ec23643_11235_1_308 (ec23643_11235_1_749 e) (ec23643_11235_1_840 e)) (ec23643_11235_1_786 e ec23643_11235_1_256 ec23643_11235_1_330 (ec23643_11235_1_735 e) (ec23643_11235_1_844 e)) ec23643_11235_1_316)) (ec23643_11235_1_788 e ec23643_11235_1_564 Bool.false (nat_lit 99) (ec23643_11235_1_789 e ec23643_11235_1_102 ec23643_11235_1_308 ec23643_11235_1_359 ec23643_11235_1_467 (ec23643_11235_1_792 e ec23643_11235_1_63 ec23643_11235_1_338 (nat_lit 100) (ec23643_11235_1_783 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47600)) (ec23643_11235_1_866 e))) (ec23643_11235_1_786 e ec23643_11235_1_281 ec23643_11235_1_308 (ec23643_11235_1_749 e) (ec23643_11235_1_840 e)) ec23643_11235_1_426))

private theorem ec23643_11235_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_501 (ec23643_11235_1_362 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) (Nat.add ec23643_11235_1_579 ec23643_11235_1_509) ec23643_11235_1_501 (ec23643_11235_1_362 e) (Nat.add ec23643_11235_1_282 ec23643_11235_1_263) (ec23643_11235_1_155 ec23643_11235_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_687 e) ec23643_11235_1_330 ec23643_11235_1_345 ec23643_11235_1_282 ec23643_11235_1_263 (ec23643_11235_1_686 e ec23643_11235_1_85 ec23643_11235_1_330 (ec23643_11235_1_582 e) (ec23643_11235_1_685 e)) (ec23643_11235_1_693 e ec23643_11235_1_318 ec23643_11235_1_242 (nat_lit 8) (ec23643_11235_1_686 e ec23643_11235_1_15 ec23643_11235_1_318 ec23643_11235_1_194 (ec23643_11235_1_824 e)))) (ec23643_11235_1_683 e ec23643_11235_1_39 (ec23643_11235_1_362 e) ec23643_11235_1_457 (ec23643_11235_1_780 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_11235_1_897 e ec_h0)

private theorem ec23643_11235_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_600 ec23643_11235_1_389) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_794 e ec23643_11235_1_600 ec23643_11235_1_389 Bool.false Bool.true (ec23643_11235_1_788 e ec23643_11235_1_588 Bool.false (nat_lit 99) (ec23643_11235_1_793 e ec23643_11235_1_330 (ec23643_11235_1_111 e) ec23643_11235_1_463 ec23643_11235_1_413 (ec23643_11235_1_783 e ec23643_11235_1_256 ec23643_11235_1_330 (ec23643_11235_1_735 e) (ec23643_11235_1_844 e)) (ec23643_11235_1_860 e) (ec23643_11235_1_523 e ec_h0))) (ec23643_11235_1_788 e ec23643_11235_1_355 Bool.true (nat_lit 9369) (ec23643_11235_1_787 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_784 e)) (ec23643_11235_1_867 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec23643_11235_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_339 e) ec23643_11235_1_329 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_339 e) ec23643_11235_1_329) (ec23643_11235_1_362 e) ec23643_11235_1_501 (ec23643_11235_1_43 (nat_lit 8) (ec23643_11235_1_339 e) ec23643_11235_1_314 (ec23643_11235_1_581 e ec_h0)) (ec23643_11235_1_912 e ec_h0)

private theorem ec23643_11235_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_329 (ec23643_11235_1_339 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec23643_11235_1_339 e) ec23643_11235_1_329 (ec23643_11235_1_914 e ec_h0)

private theorem ec23643_11235_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) ec23643_11235_1_734 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_611 ec23643_11235_1_734) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d ec23643_11235_1_611 ec23643_11235_1_734 Bool.false Bool.true (ec23643_11235_1_910 e d)

private theorem ec23643_11235_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_662 ec23643_11235_1_742) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_794 e ec23643_11235_1_662 ec23643_11235_1_742 Bool.true Bool.true (ec23643_11235_1_913 e ec_h0)

private theorem ec23643_11235_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_445 ec23643_11235_1_443) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_902 e ec_h0 (ec23643_11235_1_678 e ec23643_11235_1_418 Bool.true (nat_lit 63) (ec23643_11235_1_679 e ec23643_11235_1_344 ec23643_11235_1_108 ec23643_11235_1_279 ec23643_11235_1_227 (ec23643_11235_1_676 e ec23643_11235_1_318 ec23643_11235_1_258 (nat_lit 10) (ec23643_11235_1_667 e ec23643_11235_1_42 ec23643_11235_1_318 ec23643_11235_1_347 (ec23643_11235_1_777 e))) (ec23643_11235_1_675 e ec23643_11235_1_63 ec23643_11235_1_196 (nat_lit 7) (ec23643_11235_1_833 e)) ec23643_11235_1_841))

private theorem ec23643_11235_1_919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) ec23643_11235_1_452 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_592 ec23643_11235_1_452) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_673 e ec23643_11235_1_592 ec23643_11235_1_452 Bool.true Bool.true (ec23643_11235_1_918 e ec_h0)

private theorem ec23643_11235_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_306 d) (ec23643_11235_1_401 e)) (Nat.add ec23643_11235_1_436 ec23643_11235_1_453) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_816 e d (ec23643_11235_1_306 d) (ec23643_11235_1_401 e) ec23643_11235_1_436 ec23643_11235_1_453 (ec23643_11235_1_810 e d ec23643_11235_1_84 (ec23643_11235_1_306 d) (ec23643_11235_1_624 e d) (ec23643_11235_1_870 e d)) (ec23643_11235_1_810 e d ec23643_11235_1_118 (ec23643_11235_1_401 e) (ec23643_11235_1_691 e d) (ec23643_11235_1_869 e d))

private theorem ec23643_11235_1_921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_598 ec23643_11235_1_596) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_598 ec23643_11235_1_596 Bool.false Bool.false (ec23643_11235_1_788 e ec23643_11235_1_587 Bool.false (nat_lit 99) (ec23643_11235_1_789 e (ec23643_11235_1_357 e) (ec23643_11235_1_393 e) ec23643_11235_1_450 ec23643_11235_1_439 (ec23643_11235_1_783 e ec23643_11235_1_245 (ec23643_11235_1_357 e) (ec23643_11235_1_708 e) (ec23643_11235_1_847 e)) (ec23643_11235_1_786 e ec23643_11235_1_171 (ec23643_11235_1_393 e) (ec23643_11235_1_671 e) (ec23643_11235_1_851 e)) (ec23643_11235_1_354 e))) (ec23643_11235_1_788 e ec23643_11235_1_593 Bool.false (nat_lit 99) (ec23643_11235_1_789 e (ec23643_11235_1_154 e) (ec23643_11235_1_357 e) ec23643_11235_1_440 ec23643_11235_1_455 (ec23643_11235_1_792 e (ec23643_11235_1_111 e) ec23643_11235_1_422 (nat_lit 3) (ec23643_11235_1_783 e ec23643_11235_1_146 (ec23643_11235_1_111 e) (ec23643_11235_1_619 e) (ec23643_11235_1_855 e))) (ec23643_11235_1_786 e ec23643_11235_1_245 (ec23643_11235_1_357 e) (ec23643_11235_1_708 e) (ec23643_11235_1_847 e)) (ec23643_11235_1_295 e)))

private theorem ec23643_11235_1_922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @LT.lt Real Real.instLT ec23643_11235_1_98 ec23643_11235_1_314 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_398 ec23643_11235_1_473) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_879 e d (ec23643_11235_1_810 e d ec23643_11235_1_246 ec23643_11235_1_314 (ec23643_11235_1_738 e d) (ec23643_11235_1_865 e d))

private theorem ec23643_11235_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_634 ec23643_11235_1_654) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d ec23643_11235_1_634 ec23643_11235_1_654 Bool.false Bool.false (ec23643_11235_1_821 e d ec23643_11235_1_630 Bool.false (nat_lit 99) (ec23643_11235_1_815 e d (ec23643_11235_1_484 e) (ec23643_11235_1_464 e) ec23643_11235_1_487 ec23643_11235_1_499 (ec23643_11235_1_812 e d ec23643_11235_1_289 (ec23643_11235_1_484 e) (ec23643_11235_1_763 e d) (ec23643_11235_1_857 e d)) (ec23643_11235_1_856 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_11235_1_464 e)).2)) (ec23643_11235_1_821 e d ec23643_11235_1_650 Bool.false (nat_lit 25499) (ec23643_11235_1_817 e d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_11235_1_339 e)) (ec23643_11235_1_464 e) ec23643_11235_1_521 ec23643_11235_1_499 (ec23643_11235_1_822 e d (ec23643_11235_1_339 e) ec23643_11235_1_514 (nat_lit 2) (ec23643_11235_1_812 e d ec23643_11235_1_333 (ec23643_11235_1_339 e) (ec23643_11235_1_800 e d) (ec23643_11235_1_811 e d))) (ec23643_11235_1_856 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_11235_1_464 e) (ec23643_11235_1_339 e) Bool.false (nat_lit 2) (nat_lit 0) (ec23643_11235_1_461 e))))

private theorem ec23643_11235_1_924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_592 ec23643_11235_1_452) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_919 e ec_h0 (ec23643_11235_1_673 e ec23643_11235_1_298 ec23643_11235_1_274 Bool.false Bool.true (ec23643_11235_1_678 e ec23643_11235_1_260 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_669 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_101 (nat_lit 0) ec23643_11235_1_238 (ec23643_11235_1_674 e) (ec23643_11235_1_661 e ec23643_11235_1_11 ec23643_11235_1_101 ec23643_11235_1_165 (ec23643_11235_1_806 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec23643_11235_1_678 e ec23643_11235_1_233 Bool.true (nat_lit 186121791) (ec23643_11235_1_679 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_196 (ec23643_11235_1_674 e) (ec23643_11235_1_833 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))

private theorem ec23643_11235_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @LT.lt Real Real.instLT ec23643_11235_1_346 ec23643_11235_1_112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_466 ec23643_11235_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_819 e d ec23643_11235_1_346 ec23643_11235_1_112 ec23643_11235_1_466 ec23643_11235_1_404 (ec23643_11235_1_822 e d ec23643_11235_1_318 ec23643_11235_1_462 (nat_lit 100) (ec23643_11235_1_812 e d ec23643_11235_1_186 ec23643_11235_1_318 (ec23643_11235_1_719 e d) (ec23643_11235_1_868 e d))) (ec23643_11235_1_820 e d ec23643_11235_1_63 ec23643_11235_1_381 (nat_lit 70) (ec23643_11235_1_874 e d))

private theorem ec23643_11235_1_926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_466 ec23643_11235_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_925 e d OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec23643_11235_1_927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @LT.lt Real Real.instLT ec23643_11235_1_101 (ec23643_11235_1_528 e d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_416 ec23643_11235_1_408) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_819 e d ec23643_11235_1_101 (ec23643_11235_1_528 e d) ec23643_11235_1_416 ec23643_11235_1_408 (ec23643_11235_1_812 e d ec23643_11235_1_37 ec23643_11235_1_101 (ec23643_11235_1_591 e d) (ec23643_11235_1_871 e d)) (ec23643_11235_1_810 e d ec23643_11235_1_12 (ec23643_11235_1_528 e d) ec23643_11235_1_198 (ec23643_11235_1_872 e d))

private theorem ec23643_11235_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) ec23643_11235_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_585 ec23643_11235_1_740) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d ec23643_11235_1_585 ec23643_11235_1_740 Bool.true Bool.false (ec23643_11235_1_926 e d)

private theorem ec23643_11235_1_929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @LT.lt Real Real.instLT (ec23643_11235_1_306 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_57 d) ec23643_11235_1_343) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_433 ec23643_11235_1_626) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_819 e d (ec23643_11235_1_306 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_57 d) ec23643_11235_1_343) ec23643_11235_1_433 ec23643_11235_1_626 (ec23643_11235_1_812 e d ec23643_11235_1_84 (ec23643_11235_1_306 d) (ec23643_11235_1_624 e d) (ec23643_11235_1_870 e d)) (ec23643_11235_1_816 e d (ec23643_11235_1_57 d) ec23643_11235_1_343 ec23643_11235_1_503 ec23643_11235_1_474 (ec23643_11235_1_810 e d ec23643_11235_1_326 (ec23643_11235_1_57 d) (ec23643_11235_1_798 e d) (ec23643_11235_1_843 e d)) (ec23643_11235_1_820 e d ec23643_11235_1_318 ec23643_11235_1_458 (nat_lit 1) (ec23643_11235_1_810 e d ec23643_11235_1_186 ec23643_11235_1_318 (ec23643_11235_1_719 e d) (ec23643_11235_1_868 e d))))

private theorem ec23643_11235_1_930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_11235_1_539 e) ec23643_11235_1_101 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) (Nat.add ec23643_11235_1_592 ec23643_11235_1_452) (ec23643_11235_1_539 e) ec23643_11235_1_101 (Nat.add ec23643_11235_1_277 ec23643_11235_1_285) (ec23643_11235_1_162 ec23643_11235_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_669 e) (ec23643_11235_1_401 e) ec23643_11235_1_342 ec23643_11235_1_277 ec23643_11235_1_285 (ec23643_11235_1_661 e ec23643_11235_1_78 (ec23643_11235_1_401 e) ec23643_11235_1_526 (ec23643_11235_1_660 e)) (ec23643_11235_1_675 e ec23643_11235_1_318 ec23643_11235_1_268 (nat_lit 64) (ec23643_11235_1_661 e ec23643_11235_1_42 ec23643_11235_1_318 ec23643_11235_1_347 (ec23643_11235_1_777 e)))) (ec23643_11235_1_667 e ec23643_11235_1_11 ec23643_11235_1_101 ec23643_11235_1_165 (ec23643_11235_1_806 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_11235_1_924 e ec_h0)

private theorem ec23643_11235_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec23643_11235_1_63 (ec23643_11235_1_399 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec23643_11235_1_63 (ec23643_11235_1_399 e)) ec23643_11235_1_101 (ec23643_11235_1_539 e) (ec23643_11235_1_56 ec23643_11235_1_63 (ec23643_11235_1_380 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (ec23643_11235_1_930 e ec_h0)

private theorem ec23643_11235_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_11235_1_399 e) ec23643_11235_1_63 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 ec23643_11235_1_63 (ec23643_11235_1_399 e) (ec23643_11235_1_931 e ec_h0)

private theorem ec23643_11235_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_533 ec23643_11235_1_717) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_769 e d ec23643_11235_1_533 ec23643_11235_1_717 Bool.true Bool.false (ec23643_11235_1_769 e d ec23643_11235_1_350 ec23643_11235_1_390 Bool.true Bool.false (ec23643_11235_1_768 e d ec23643_11235_1_320 Bool.true (nat_lit 1208925819614629173657597) (ec23643_11235_1_767 e d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_310 (ec23643_11235_1_762 e d) (ec23643_11235_1_858 e d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec23643_11235_1_768 e d ec23643_11235_1_364 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_11235_1_761 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_101 (nat_lit 0) ec23643_11235_1_340 (ec23643_11235_1_762 e d) (ec23643_11235_1_760 e d ec23643_11235_1_51 ec23643_11235_1_101 (ec23643_11235_1_586 e d) (ec23643_11235_1_850 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec23643_11235_1_905 e d)

private theorem ec23643_11235_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_427 ec23643_11235_1_456) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_899 e d (ec23643_11235_1_821 e d ec23643_11235_1_435 Bool.false (nat_lit 99) (ec23643_11235_1_817 e d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_101 (nat_lit 0) ec23643_11235_1_412 (ec23643_11235_1_823 e d) (ec23643_11235_1_810 e d ec23643_11235_1_37 ec23643_11235_1_101 (ec23643_11235_1_591 e d) (ec23643_11235_1_871 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))

private theorem ec23643_11235_1_935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.add ec23643_11235_1_230 ec23643_11235_1_218) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_729 e d (ec23643_11235_1_399 e) ec23643_11235_1_63 ec23643_11235_1_230 ec23643_11235_1_218 (ec23643_11235_1_726 e d (ec23643_11235_1_380 e) ec23643_11235_1_182 (nat_lit 18446744073709551616) (ec23643_11235_1_724 e d (nat_lit 1) (ec23643_11235_1_380 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825856)) (ec23643_11235_1_839 e d))) (ec23643_11235_1_838 e d) (ec23643_11235_1_932 e ec_h0)

private theorem ec23643_11235_1_936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) ec23643_11235_1_770 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_741 ec23643_11235_1_770) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_769 e d ec23643_11235_1_741 ec23643_11235_1_770 Bool.true Bool.true (ec23643_11235_1_933 e d)

private theorem ec23643_11235_1_937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) ec23643_11235_1_620 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.add ec23643_11235_1_385 ec23643_11235_1_620) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_727 e d ec23643_11235_1_385 ec23643_11235_1_620 Bool.true Bool.true (ec23643_11235_1_935 e ec_h0 d)

private theorem ec23643_11235_1_938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_478 ec23643_11235_1_513) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_819 e d ec23643_11235_1_329 (ec23643_11235_1_339 e) ec23643_11235_1_478 ec23643_11235_1_513 (ec23643_11235_1_822 e d ec23643_11235_1_314 ec23643_11235_1_468 (nat_lit 256) (ec23643_11235_1_812 e d ec23643_11235_1_246 ec23643_11235_1_314 (ec23643_11235_1_738 e d) (ec23643_11235_1_865 e d))) (ec23643_11235_1_810 e d ec23643_11235_1_333 (ec23643_11235_1_339 e) (ec23643_11235_1_800 e d) (ec23643_11235_1_811 e d)) (ec23643_11235_1_915 e ec_h0)

private theorem ec23643_11235_1_939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ (nat_lit 50999)) ec23643_11235_1_632) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_821 e d ec23643_11235_1_632 Bool.true (nat_lit 50999) (ec23643_11235_1_938 e ec_h0 d)

private theorem ec23643_11235_1_940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_384 e) ec23643_11235_1_98 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_898 e ec_h0 (ec23643_11235_1_903 e ec_h0)

private theorem ec23643_11235_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_98 (ec23643_11235_1_384 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec23643_11235_1_384 e) ec23643_11235_1_98 (ec23643_11235_1_940 e ec_h0)

private theorem ec23643_11235_1_942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Real (ec23643_11235_1_528 e d) (ec23643_11235_1_515 e d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_400 ec23643_11235_1_583) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_815 e d (ec23643_11235_1_528 e d) (ec23643_11235_1_515 e d) ec23643_11235_1_400 ec23643_11235_1_583 (ec23643_11235_1_812 e d ec23643_11235_1_12 (ec23643_11235_1_528 e d) ec23643_11235_1_198 (ec23643_11235_1_872 e d)) (ec23643_11235_1_920 e d)

private theorem ec23643_11235_1_943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_398 ec23643_11235_1_473) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_922 e d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 ec23643_11235_1_314 ec23643_11235_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec23643_11235_1_314 ec23643_11235_1_98) ec23643_11235_1_330 ec23643_11235_1_429 (ec23643_11235_1_56 ec23643_11235_1_314 ec23643_11235_1_63 ec23643_11235_1_317) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 (Nat.add ec23643_11235_1_538 ec23643_11235_1_518) ec23643_11235_1_429 ec23643_11235_1_330 (Nat.add ec23643_11235_1_244 ec23643_11235_1_284) (ec23643_11235_1_153 ec23643_11235_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 ec23643_11235_1_637 ec23643_11235_1_101 ec23643_11235_1_342 ec23643_11235_1_244 ec23643_11235_1_284 (ec23643_11235_1_639 ec23643_11235_1_20 ec23643_11235_1_101 ec23643_11235_1_204 ec23643_11235_1_801) (ec23643_11235_1_643 ec23643_11235_1_318 ec23643_11235_1_255 (nat_lit 64) (ec23643_11235_1_639 ec23643_11235_1_38 ec23643_11235_1_318 ec23643_11235_1_348 ec23643_11235_1_772))) (ec23643_11235_1_640 ec23643_11235_1_79 ec23643_11235_1_330 ec23643_11235_1_524 ec23643_11235_1_638) (nat_lit 9) ((by decide +kernel)) (ec23643_11235_1_642 ec23643_11235_1_538 ec23643_11235_1_518 Bool.true Bool.true (ec23643_11235_1_642 ec23643_11235_1_297 ec23643_11235_1_442 Bool.false Bool.true (ec23643_11235_1_647 ec23643_11235_1_257 Bool.false (nat_lit 9) (ec23643_11235_1_645 ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_236 (nat_lit 0) (ec23643_11235_1_640 ec23643_11235_1_20 ec23643_11235_1_101 ec23643_11235_1_204 ec23643_11235_1_801) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec23643_11235_1_637) ec23643_11235_1_211)) (ec23643_11235_1_647 ec23643_11235_1_421 Bool.true (nat_lit 63) (ec23643_11235_1_644 ec23643_11235_1_344 ec23643_11235_1_108 ec23643_11235_1_286 ec23643_11235_1_226 (ec23643_11235_1_646 ec23643_11235_1_318 ec23643_11235_1_262 (nat_lit 10) (ec23643_11235_1_640 ec23643_11235_1_38 ec23643_11235_1_318 ec23643_11235_1_348 ec23643_11235_1_772)) (ec23643_11235_1_643 ec23643_11235_1_63 ec23643_11235_1_197 (nat_lit 7) ec23643_11235_1_829) ec23643_11235_1_841))) (ec23643_11235_1_642 ec23643_11235_1_449 ec23643_11235_1_272 Bool.false Bool.true (ec23643_11235_1_647 ec23643_11235_1_417 Bool.false (nat_lit 9) (ec23643_11235_1_645 ec23643_11235_1_102 ec23643_11235_1_330 ec23643_11235_1_219 ec23643_11235_1_292 (ec23643_11235_1_646 ec23643_11235_1_63 ec23643_11235_1_190 (nat_lit 100) (ec23643_11235_1_640 (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec23643_11235_1_825)) (ec23643_11235_1_639 ec23643_11235_1_79 ec23643_11235_1_330 ec23643_11235_1_524 ec23643_11235_1_638) ec23643_11235_1_732)) (ec23643_11235_1_647 ec23643_11235_1_248 Bool.true (nat_lit 551) (ec23643_11235_1_644 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec23643_11235_1_637) ec23643_11235_1_829 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))))

private theorem ec23643_11235_1_944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_578 ec23643_11235_1_709) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_578 ec23643_11235_1_709 Bool.false Bool.false (ec23643_11235_1_788 e ec23643_11235_1_560 Bool.false (nat_lit 99) (ec23643_11235_1_795 e (ec23643_11235_1_362 e) (ec23643_11235_1_159 e) ec23643_11235_1_410 ec23643_11235_1_434 (ec23643_11235_1_783 e ec23643_11235_1_87 (ec23643_11235_1_362 e) ec23643_11235_1_505 (ec23643_11235_1_859 e)) (ec23643_11235_1_790 e (ec23643_11235_1_111 e) ec23643_11235_1_413 (nat_lit 2) (ec23643_11235_1_860 e)) (ec23643_11235_1_296 e))) (ec23643_11235_1_921 e)

private theorem ec23643_11235_1_945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ (nat_lit 13055999)) ec23643_11235_1_584) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_821 e d ec23643_11235_1_584 Bool.true (nat_lit 13055999) (ec23643_11235_1_943 e d)

private theorem ec23643_11235_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_551 ec23643_11235_1_718) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_906 e (ec23643_11235_1_911 e)

private theorem ec23643_11235_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_771 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_745 ec23643_11235_1_771) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_745 ec23643_11235_1_771 Bool.false Bool.false (ec23643_11235_1_944 e)

private theorem ec23643_11235_1_948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_321 ec23643_11235_1_397) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_767 e d ec23643_11235_1_98 (ec23643_11235_1_384 e) ec23643_11235_1_321 ec23643_11235_1_397 (ec23643_11235_1_764 e d ec23643_11235_1_63 ec23643_11235_1_304 (nat_lit 18446744073709551616) (ec23643_11235_1_759 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700135440)) (ec23643_11235_1_854 e d))) (ec23643_11235_1_759 e d ec23643_11235_1_202 (ec23643_11235_1_369 e) (ec23643_11235_1_720 e d) (ec23643_11235_1_842 e d)) (ec23643_11235_1_941 e ec_h0)

private theorem ec23643_11235_1_949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.mul (Nat.succ (nat_lit 65535)) ec23643_11235_1_517) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_768 e d ec23643_11235_1_517 Bool.true (nat_lit 65535) (ec23643_11235_1_948 e ec_h0 d)

private theorem ec23643_11235_1_950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_585 ec23643_11235_1_740) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_928 e d (ec23643_11235_1_923 e d)

private theorem ec23643_11235_1_951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_662 ec23643_11235_1_742) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_917 e ec_h0 (ec23643_11235_1_946 e)

private theorem ec23643_11235_1_952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_778 ec23643_11235_1_809) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_794 e ec23643_11235_1_778 ec23643_11235_1_809 Bool.true Bool.false (ec23643_11235_1_951 e ec_h0)

private theorem ec23643_11235_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_768 e d

private theorem ec23643_11235_1_956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_40 (ec23643_11235_1_699 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_703 e d

private theorem ec23643_11235_1_957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_5 ec23643_11235_1_208 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_733 e d

private theorem ec23643_11235_1_958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_139 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_724 e d

private theorem ec23643_11235_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d

private theorem ec23643_11235_1_961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_760 e d

private theorem ec23643_11235_1_962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_556 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_556 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_556 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_559 e d

private theorem ec23643_11235_1_964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_75 (ec23643_11235_1_707 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_712 e d

private theorem ec23643_11235_1_967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_46 (ec23643_11235_1_610 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_803 e d

private theorem ec23643_11235_1_968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_86 (ec23643_11235_1_628 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_808 e d

private theorem ec23643_11235_1_970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_728 e d

private theorem ec23643_11235_1_971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_139 (ec23643_11235_1_715 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_722 e d

private theorem ec23643_11235_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_40 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_702 e d

private theorem ec23643_11235_1_974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_701 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_705 e d

private theorem ec23643_11235_1_975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_9 (ec23643_11235_1_590 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_799 e d

private theorem ec23643_11235_1_976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_51 (ec23643_11235_1_586 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_853 e d

private theorem ec23643_11235_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_769 e d

private theorem ec23643_11235_1_980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_41 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_557 e d

private theorem ec23643_11235_1_981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_26 ec23643_11235_1_180 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_831 e d

private theorem ec23643_11235_1_982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_41 (ec23643_11235_1_541 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_555 e d

private theorem ec23643_11235_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_711 e d

private theorem ec23643_11235_1_988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec23643_11235_1_61 (ec23643_11235_1_520 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_11235_1_61 (ec23643_11235_1_520 e d)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_552 e d

private theorem ec23643_11235_1_989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_40 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_704 e d

private theorem ec23643_11235_1_990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_139 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_721 e d

private theorem ec23643_11235_1_991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_714 e d

private theorem ec23643_11235_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_821 e d

private theorem ec23643_11235_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_283 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_759 e d

private theorem ec23643_11235_1_995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_41 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_554 e d

private theorem ec23643_11235_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → @LT.lt Real Real.instLT ec23643_11235_1_63 (ec23643_11235_1_985 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec23643_11235_1_985 e d) ec23643_11235_1_63 h

private theorem ec23643_11235_1_997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → @LT.lt Real Real.instLT ec23643_11235_1_63 (ec23643_11235_1_973 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ ec23643_11235_1_138 (ec23643_11235_1_707 e d) (Nat.add ec23643_11235_1_325 ec23643_11235_1_379) ec23643_11235_1_63 (ec23643_11235_1_973 e d) ec23643_11235_1_134 ec23643_11235_1_214 (ec23643_11235_1_986 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_11235_1_981 e d)) (ec23643_11235_1_991 e d ec23643_11235_1_46 (ec23643_11235_1_973 e d) (ec23643_11235_1_953 e d) (ec23643_11235_1_964 e d)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_977 e d) ec23643_11235_1_325 ec23643_11235_1_379 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_977 e d) ec23643_11235_1_63 (ec23643_11235_1_985 e d) ec23643_11235_1_140 ec23643_11235_1_166 (ec23643_11235_1_991 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_11235_1_981 e d)) (ec23643_11235_1_986 e d ec23643_11235_1_26 (ec23643_11235_1_985 e d) ec23643_11235_1_180 (ec23643_11235_1_967 e d)) (ec23643_11235_1_996 e d h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_11235_1_977 e d) (ec23643_11235_1_985 e d) (ec23643_11235_1_959 e d) ec23643_11235_1_191 ec23643_11235_1_265 (ec23643_11235_1_991 e d ec23643_11235_1_26 (ec23643_11235_1_985 e d) ec23643_11235_1_180 (ec23643_11235_1_967 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_977 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_973 e d) (nat_lit 0) ec23643_11235_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_11235_1_977 e d)) (ec23643_11235_1_986 e d ec23643_11235_1_46 (ec23643_11235_1_973 e d) (ec23643_11235_1_953 e d) (ec23643_11235_1_964 e d))) (ec23643_11235_1_988 e d)))

private theorem ec23643_11235_1_998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec23643_11235_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec23643_11235_1_973 e d)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ ec23643_11235_1_52 (nat_lit 0) ec23643_11235_1_63 (ec23643_11235_1_973 e d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec23643_11235_1_997 e d h)

private theorem ec23643_11235_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_291 d) (ec23643_11235_1_380 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_291 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_380 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_11235_1_291 d) (ec23643_11235_1_380 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (Nat.add ec23643_11235_1_144 ec23643_11235_1_305) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_973 e d) (nat_lit 0) (ec23643_11235_1_53 ec23643_11235_1_9) (ec23643_11235_1_974 e d) (ec23643_11235_1_989 e d ec23643_11235_1_9 (ec23643_11235_1_973 e d) (ec23643_11235_1_963 e d) (ec23643_11235_1_956 e d)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_955 e d) ec23643_11235_1_144 ec23643_11235_1_305 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_11235_1_955 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_985 e d) (nat_lit 0) ec23643_11235_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_955 e d)) (ec23643_11235_1_972 e d (nat_lit 1) (ec23643_11235_1_985 e d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec23643_11235_1_975 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (ec23643_11235_1_985 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (ec23643_11235_1_996 e d h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_11235_1_955 e d) (ec23643_11235_1_985 e d) (ec23643_11235_1_959 e d) ec23643_11235_1_68 ec23643_11235_1_203 (ec23643_11235_1_989 e d (nat_lit 1) (ec23643_11235_1_985 e d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec23643_11235_1_975 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_955 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_973 e d) (nat_lit 0) ec23643_11235_1_128 (ec23643_11235_1_974 e d) (ec23643_11235_1_972 e d ec23643_11235_1_9 (ec23643_11235_1_973 e d) (ec23643_11235_1_963 e d) (ec23643_11235_1_956 e d))) (ec23643_11235_1_988 e d))))

private theorem ec23643_11235_1_1000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast d) (OAI.NumberTheory.Transcendence.Mobile.Config.maxDepth (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) → Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) (hd : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast d) (OAI.NumberTheory.Transcendence.Mobile.Config.maxDepth (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) (Nat.add ec23643_11235_1_778 ec23643_11235_1_809) (ec23643_11235_1_952 e ec_h0 (ec23643_11235_1_947 e (ec23643_11235_1_888 e (ec23643_11235_1_907 e ec_h0 (ec23643_11235_1_788 e ec23643_11235_1_681 Bool.false (nat_lit 99) (ec23643_11235_1_876 e (ec23643_11235_1_896 e ec_h0 (ec23643_11235_1_883 e d (ec23643_11235_1_960 e d ec23643_11235_1_802 ec23643_11235_1_826 Bool.true Bool.true (ec23643_11235_1_960 e d ec23643_11235_1_731 ec23643_11235_1_757 Bool.true Bool.true (ec23643_11235_1_960 e d ec23643_11235_1_636 ec23643_11235_1_589 Bool.false Bool.true (ec23643_11235_1_992 e d ec23643_11235_1_633 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_11235_1_813 e d) (ec23643_11235_1_57 d) (ec23643_11235_1_484 e) ec23643_11235_1_504 ec23643_11235_1_489 (ec23643_11235_1_812 e d ec23643_11235_1_326 (ec23643_11235_1_57 d) (ec23643_11235_1_798 e d) (ec23643_11235_1_843 e d)) (ec23643_11235_1_810 e d ec23643_11235_1_289 (ec23643_11235_1_484 e) (ec23643_11235_1_763 e d) (ec23643_11235_1_857 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec23643_11235_1_29 d) (ec23643_11235_1_469 e) hd (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec23643_11235_1_29 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_29 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec23643_11235_1_984 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_11235_1_380 e) (ec23643_11235_1_29 d)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_380 e) (ec23643_11235_1_382 e).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (Nat.add ec23643_11235_1_319 ec23643_11235_1_210) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_984 e d) (nat_lit 0) (ec23643_11235_1_65 ec23643_11235_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_11235_1_969 e d)) (ec23643_11235_1_995 e d ec23643_11235_1_5 (ec23643_11235_1_984 e d) ec23643_11235_1_208 (ec23643_11235_1_982 e d)) (nat_lit 18446744073709551615) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_11235_1_969 e d) ec23643_11235_1_319 ec23643_11235_1_210 Bool.true Bool.true (ec23643_11235_1_962 e d ec23643_11235_1_110 (ec23643_11235_1_987 e d) ec23643_11235_1_133 ec23643_11235_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_11235_1_969 e d) ec23643_11235_1_63 ec23643_11235_1_69 (nat_lit 18446744073709551615) (ec23643_11235_1_995 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924)) (ec23643_11235_1_957 e d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_969 e d) (ec23643_11235_1_984 e d) ec23643_11235_1_145 (nat_lit 18446744073709551616) (ec23643_11235_1_980 e d ec23643_11235_1_5 (ec23643_11235_1_984 e d) ec23643_11235_1_208 (ec23643_11235_1_982 e d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (Nat.add ec23643_11235_1_385 ec23643_11235_1_620) ec23643_11235_1_110 (ec23643_11235_1_987 e d) (Nat.mul (nat_lit 18446744073709551615) ec23643_11235_1_218) (Nat.mul (nat_lit 18446744073709551616) ec23643_11235_1_261) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_11235_1_965 e d) ec23643_11235_1_63 ec23643_11235_1_218 (nat_lit 18446744073709551615) (ec23643_11235_1_838 e d)) (ec23643_11235_1_726 e d (ec23643_11235_1_984 e d) ec23643_11235_1_261 (nat_lit 18446744073709551616) (ec23643_11235_1_958 e d ec23643_11235_1_31 (ec23643_11235_1_984 e d) (ec23643_11235_1_488 e) (ec23643_11235_1_968 e d))) (nat_lit 0) ((by decide +kernel)) (ec23643_11235_1_937 e ec_h0 d (ec23643_11235_1_727 e d ec23643_11235_1_444 ec23643_11235_1_506 Bool.true Bool.false (ec23643_11235_1_970 e d ec23643_11235_1_419 Bool.true (nat_lit 18446744073709551615) (ec23643_11235_1_729 e d ec23643_11235_1_63 (ec23643_11235_1_973 e d) ec23643_11235_1_241 ec23643_11235_1_278 (ec23643_11235_1_958 e d ec23643_11235_1_1 ec23643_11235_1_63 (ec23643_11235_1_430 e) (ec23643_11235_1_834 e d)) (ec23643_11235_1_990 e d ec23643_11235_1_86 (ec23643_11235_1_973 e d) (ec23643_11235_1_979 e d) (ec23643_11235_1_971 e d)) (ec23643_11235_1_997 e d h))) (ec23643_11235_1_970 e d ec23643_11235_1_496 Bool.false (nat_lit 18446744073709551615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_11235_1_965 e d) (ec23643_11235_1_973 e d) (ec23643_11235_1_994 e d) ec23643_11235_1_294 ec23643_11235_1_387 (ec23643_11235_1_958 e d ec23643_11235_1_86 (ec23643_11235_1_973 e d) (ec23643_11235_1_979 e d) (ec23643_11235_1_971 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_11235_1_965 e d) (ec23643_11235_1_984 e d) (ec23643_11235_1_380 e) ec23643_11235_1_267 ec23643_11235_1_200 (ec23643_11235_1_990 e d ec23643_11235_1_31 (ec23643_11235_1_984 e d) (ec23643_11235_1_488 e) (ec23643_11235_1_968 e d)) (ec23643_11235_1_990 e d (nat_lit 1) (ec23643_11235_1_380 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825856)) (ec23643_11235_1_839 e d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec23643_11235_1_380 e) (ec23643_11235_1_291 d) (ec23643_11235_1_184 d) (ec23643_11235_1_973 e d) (ec23643_11235_1_994 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec23643_11235_1_447 e (ec23643_11235_1_291 d)) (ec23643_11235_1_973 e d) (ec23643_11235_1_966 e d) (ec23643_11235_1_395 e (ec23643_11235_1_291 d) (ec23643_11235_1_475 e) (ec23643_11235_1_411 d) (ec23643_11235_1_966 e d) (ec23643_11235_1_391 e) (ec23643_11235_1_302 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec23643_11235_1_291 d) (ec23643_11235_1_475 e) ec23643_11235_1_63 (ec23643_11235_1_475 e) (ec23643_11235_1_482 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec23643_11235_1_291 d) (ec23643_11235_1_380 e) (ec23643_11235_1_411 d) (ec23643_11235_1_475 e) (ec23643_11235_1_966 e d) (ec23643_11235_1_302 d) (ec23643_11235_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec23643_11235_1_291 d) ec23643_11235_1_63 (ec23643_11235_1_475 e) (ec23643_11235_1_475 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec23643_11235_1_475 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec23643_11235_1_380 e) (ec23643_11235_1_29 d) ec23643_11235_1_63 (ec23643_11235_1_984 e d) (ec23643_11235_1_380 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec23643_11235_1_984 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec23643_11235_1_475 e) (ec23643_11235_1_380 e) (ec23643_11235_1_475 e) (ec23643_11235_1_395 e ec23643_11235_1_63 (ec23643_11235_1_475 e) ec23643_11235_1_63 (ec23643_11235_1_475 e) (ec23643_11235_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec23643_11235_1_63) (ec23643_11235_1_482 e)) (ec23643_11235_1_391 e))) (ec23643_11235_1_205 d)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_11235_1_969 e d) ec23643_11235_1_117 Bool.true (nat_lit 18446744073709551614) (ec23643_11235_1_962 e d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_11235_1_969 e d)) (ec23643_11235_1_980 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924)) (ec23643_11235_1_957 e d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))))) (ec23643_11235_1_934 e d)) (ec23643_11235_1_950 e d)) (ec23643_11235_1_960 e d ec23643_11235_1_753 ec23643_11235_1_774 Bool.true Bool.true (ec23643_11235_1_916 e d (ec23643_11235_1_960 e d ec23643_11235_1_677 ec23643_11235_1_599 Bool.false Bool.true (ec23643_11235_1_992 e d ec23643_11235_1_651 Bool.false (nat_lit 99) (ec23643_11235_1_942 e d (ec23643_11235_1_999 e d h))) (ec23643_11235_1_945 e d))) (ec23643_11235_1_960 e d ec23643_11235_1_562 ec23643_11235_1_747 Bool.true Bool.true (ec23643_11235_1_992 e d ec23643_11235_1_558 Bool.true (nat_lit 99) (ec23643_11235_1_927 e d (ec23643_11235_1_998 e d h))) (ec23643_11235_1_960 e d ec23643_11235_1_698 ec23643_11235_1_635 Bool.true Bool.true (ec23643_11235_1_992 e d ec23643_11235_1_696 Bool.true (nat_lit 99) (ec23643_11235_1_929 e d (ec23643_11235_1_52 (nat_lit 1) (ec23643_11235_1_291 d) (ec23643_11235_1_29 d) (ec23643_11235_1_848 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (Nat.add ec23643_11235_1_741 ec23643_11235_1_770) (ec23643_11235_1_291 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_11235_1_29 d)) ec23643_11235_1_437 (Nat.mul (nat_lit 2) ec23643_11235_1_425) (ec23643_11235_1_837 e d) (ec23643_11235_1_764 e d (ec23643_11235_1_29 d) ec23643_11235_1_425 (nat_lit 2) (ec23643_11235_1_993 e d ec23643_11235_1_223 (ec23643_11235_1_29 d) (ec23643_11235_1_739 e d) (ec23643_11235_1_836 e d))) (nat_lit 0) ((by decide +kernel)) (ec23643_11235_1_936 e d (ec23643_11235_1_978 e d ec23643_11235_1_730 ec23643_11235_1_680 Bool.true Bool.true (ec23643_11235_1_978 e d ec23643_11235_1_604 ec23643_11235_1_621 Bool.false Bool.true (ec23643_11235_1_954 e d ec23643_11235_1_601 Bool.false (nat_lit 65535) (ec23643_11235_1_765 e d (ec23643_11235_1_983 e d) (ec23643_11235_1_515 e d) ec23643_11235_1_322 ec23643_11235_1_535 (ec23643_11235_1_993 e d ec23643_11235_1_6 (ec23643_11235_1_983 e d) ec23643_11235_1_169 (ec23643_11235_1_976 e d)) (ec23643_11235_1_766 e d (ec23643_11235_1_306 d) (ec23643_11235_1_401 e) ec23643_11235_1_353 ec23643_11235_1_375 (ec23643_11235_1_961 e d ec23643_11235_1_66 (ec23643_11235_1_306 d) (ec23643_11235_1_623 e d) (ec23643_11235_1_846 e d)) (ec23643_11235_1_961 e d ec23643_11235_1_114 (ec23643_11235_1_401 e) (ec23643_11235_1_688 e d) (ec23643_11235_1_845 e d))) (ec23643_11235_1_999 e d h))) (ec23643_11235_1_885 e d)) (ec23643_11235_1_978 e d ec23643_11235_1_507 ec23643_11235_1_542 Bool.true Bool.true (ec23643_11235_1_954 e d ec23643_11235_1_497 Bool.true (nat_lit 65535) (ec23643_11235_1_767 e d ec23643_11235_1_101 (ec23643_11235_1_983 e d) ec23643_11235_1_341 ec23643_11235_1_327 (ec23643_11235_1_993 e d ec23643_11235_1_51 ec23643_11235_1_101 (ec23643_11235_1_586 e d) (ec23643_11235_1_850 e d)) (ec23643_11235_1_961 e d ec23643_11235_1_6 (ec23643_11235_1_983 e d) ec23643_11235_1_169 (ec23643_11235_1_976 e d)) (ec23643_11235_1_998 e d h))) (ec23643_11235_1_949 e ec_h0 d)))))))) (ec23643_11235_1_939 e ec_h0 d))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma obstruction_s841_oai [Compiler.Principle]
    (hv : ∀ G : Strategy e.setup, w.Valid → Victory G w z)
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) :
    ¬ Collapse w z d := by
  intro h
  obtain ⟨G⟩ := Compiler.Principle.strategy _ e.setup_valid
  have hc : 4*e.chip + (d+1)*(4*e.chip) ≤ e.setup.budget :=
    le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd) e.chip_nonneg]) e.chips_fit_s841
  have ht : 0 + (d+1)*e.tick ≤ 1 := by
    exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) (ec23643_11235_1_1000 e ec_h0 d hd)))
  obtain ⟨hw,hlose⟩ := lost_on_collapse_s841 G h le_rfl ht hc
  obtain ⟨u,y,ctl,hwin⟩ := hv G hw
  exact hwin (hlose refHom u y ctl)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.obstruction_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.obstruction_s841_oai
