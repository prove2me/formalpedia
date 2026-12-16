-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19680_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:30:24.733307+00:00
-- url     : https://prove2.me/submissions/9c984462-1556-4cd2-ade0-faa8ec6e3e8e

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
import Definitions.hex_5f.hex_ca.Def_OAIQ841OZ023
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
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_cc.hex_49.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18464_s841
import Theorems.hex_f7.hex_58.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18689_s841
import Theorems.hex_37.hex_96.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19148_s841
import Theorems.hex_17.hex_df.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19157_s841
import Theorems.hex_80.hex_df.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19667_s841
import Theorems.hex_b8.hex_48.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19668_s841
import Theorems.hex_90.hex_ff.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19669_s841
import Theorems.hex_4f.hex_e0.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19670_s841
import Theorems.hex_44.hex_6d.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19672_s841
import Theorems.hex_02.hex_0a.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19674_s841
import Theorems.hex_3a.hex_d6.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19675_s841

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

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem reflex (a : ℝ) : a ≤ a := le_refl _

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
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
-- module Solutions.OAIQ841OZ.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

namespace Engine

private theorem ec53842_1252_1_332 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_1252_1_336 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_199 ι ec_h0)

private theorem ec53842_1252_1_345 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ (ec53842_1252_1_336 ι ec_h0).1

private theorem ec53842_1252_1_361 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4) ec53842_1252_1_132 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 4) ec53842_1252_1_132

private theorem ec53842_1252_1_368 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_1252_1_332 (nat_lit 0)

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_438 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) ec53842_1252_1_132

private theorem ec53842_1252_1_497 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) ec53842_1252_1_132

private theorem ec53842_1252_1_514 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 s ec53842_1252_1_132 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) ec53842_1252_1_132

private theorem ec53842_1252_1_593 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_1252_1_368 (nat_lit 1)

private theorem ec53842_1252_1_595 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec53842_1252_1_482 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_1252_1_482

private theorem ec53842_1252_1_608 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_1252_1_368 (nat_lit 64)

private theorem ec53842_1252_1_623 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec53842_1252_1_368 (nat_lit 0)

private theorem ec53842_1252_1_711 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_440 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_730 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (y : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_558 ι ec_h0) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_558 ι ec_h0) y) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_1252_1_558 ι ec_h0)

private theorem ec53842_1252_1_750 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8) ec53842_1252_1_440 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_794 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_1252_1_378 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_803 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s ec53842_1252_1_378 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_808 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_826 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_830 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_440 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_854 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s ec53842_1252_1_440 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_1010 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1057 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s ec53842_1252_1_744 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1061 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_1252_1_708 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1275 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1282 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1290 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_1252_1_914

private theorem ec53842_1252_1_1307 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s ec53842_1252_1_708 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1315 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 → @LT.lt Real Real.instLT ec53842_1252_1_923 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923

private theorem ec53842_1252_1_1366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1639 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_1252_1_1123 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1680 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1737 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s ec53842_1252_1_1123 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1756 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1829 :
    @LE.le Real Real.instLE ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_2360 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 (ec53842_1252_1_1617 ι ec_h0) ec53842_1252_1_132 (ec53842_1252_1_1617 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_514 (ec53842_1252_1_1617 ι ec_h0)

private theorem ec53842_1252_1_2407 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_2354 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_2354 ι ec_h0)

private theorem ec53842_1252_1_2929 :
    @Eq Real ec53842_1252_1_923 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_1252_1_923 ec53842_1252_1_576 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_482)

private theorem ec53842_1252_1_3890 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2622 ec53842_1252_1_576 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_4053 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_923 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2929

private theorem ec53842_1252_1_4674 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_4553 ι ec_h0) → @LE.le Real Real.instLE x (ec53842_1252_1_4553 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_4553 ι ec_h0)

private theorem ec53842_1252_1_4698 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (ec53842_1252_1_4553 ι ec_h0) (ec53842_1252_1_4553 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_4553 ι ec_h0)

private theorem ec53842_1252_1_4701 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_4553 ι ec_h0) → @LE.le Real Real.instLE y (ec53842_1252_1_4553 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec53842_1252_1_4553 ι ec_h0)

private theorem ec53842_1252_1_4730 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec53842_1252_1_4553 ι ec_h0)

private theorem ec53842_1252_1_4820 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_4553 ι ec_h0) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_4553 ι ec_h0)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_4553 ι ec_h0)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_4553 ι ec_h0) (nat_lit 1048576)

private theorem ec53842_1252_1_4834 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4553 ι ec_h0) → @LT.lt Real Real.instLT (ec53842_1252_1_4553 ι ec_h0) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4553 ι ec_h0)

private theorem ec53842_1252_1_4843 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) n x → @LT.lt Real Real.instLT (ec53842_1252_1_4553 ι ec_h0) x :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec53842_1252_1_4553 ι ec_h0)

private theorem ec53842_1252_1_5036 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5039 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_502 ec53842_1252_1_4340 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5047 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5065 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5049

private theorem ec53842_1252_1_5160 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5049

private theorem ec53842_1252_1_5322 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 (ec53842_1252_1_4553 ι ec_h0) → @LT.lt Real Real.instLT (ec53842_1252_1_4553 ι ec_h0) c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1290 (ec53842_1252_1_4553 ι ec_h0)

private theorem ec53842_1252_1_6107 :
    @LE.le Real Real.instLE ec53842_1252_1_958 ec53842_1252_1_2622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2622 ec53842_1252_1_958 ec53842_1252_1_3890

private theorem ec53842_1252_1_6289 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5788 ι ec_h0) ec53842_1252_1_378 (ec53842_1252_1_5788 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_803 (ec53842_1252_1_5788 ι ec_h0)

private theorem ec53842_1252_1_6293 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5788 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5788 ι ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_789 (ec53842_1252_1_5788 ι ec_h0)

private theorem ec53842_1252_1_6303 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5788 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5788 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_755 (ec53842_1252_1_5788 ι ec_h0)

private theorem ec53842_1252_1_7801 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1307 (ec53842_1252_1_7414 ι ec_h0)

private theorem ec53842_1252_1_7802 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1117 (ec53842_1252_1_7414 ι ec_h0)

private theorem ec53842_1252_1_7805 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0) d t :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1109 (ec53842_1252_1_7414 ι ec_h0)

private theorem ec53842_1252_1_7807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1201 (ec53842_1252_1_7414 ι ec_h0)

private theorem ec53842_1252_1_7839 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7812 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7812 ι ec_h0) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_7812 ι ec_h0) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_7812 ι ec_h0)

private theorem ec53842_1252_1_7869 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7812 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7812 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_7812 ι ec_h0)

private theorem ec53842_1252_1_8740 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (ec53842_1252_1_3788 ι ec_h0) (ec53842_1252_1_4553 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4701 ι ec_h0 ec53842_1252_1_960 (ec53842_1252_1_3788 ι ec_h0) (ec53842_1252_1_4698 ι ec_h0)

private theorem ec53842_1252_1_8871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_1670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039

private theorem ec53842_1252_1_9852 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5788 ι ec_h0) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_826 (ec53842_1252_1_5788 ι ec_h0) ec53842_1252_1_85 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_1697 (ec53842_1252_1_6289 ι ec_h0)

private theorem ec53842_1252_1_10033 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (ec53842_1252_1_832 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_361 (ec53842_1252_1_1617 ι ec_h0) ec53842_1252_1_748 (ec53842_1252_1_832 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_538 (nat_lit 0) (ec53842_1252_1_438 (ec53842_1252_1_1617 ι ec_h0) (nat_lit 1) (ec53842_1252_1_558 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_2360 ι ec_h0)) (ec53842_1252_1_2407 ι ec_h0) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_2354 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_558 ι ec_h0) (nat_lit 0) ec53842_1252_1_481 (ec53842_1252_1_2407 ι ec_h0) (ec53842_1252_1_497 (ec53842_1252_1_1617 ι ec_h0) (nat_lit 1) (ec53842_1252_1_558 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_2360 ι ec_h0)) (ec53842_1252_1_345 ι ec_h0))

private theorem ec53842_1252_1_10605 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0) ec53842_1252_1_346 ec53842_1252_1_4299 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_7805 ι ec_h0 ec53842_1252_1_346 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_4299 (ec53842_1252_1_7801 ι ec_h0)

private theorem ec53842_1252_1_11092 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7414 ι ec_h0) ec53842_1252_1_30 ec53842_1252_1_1371 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_7805 ι ec_h0 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10605 ι ec_h0)

private theorem ec53842_1252_1_11549 :
    @LT.lt Real Real.instLT ec53842_1252_1_3043 ec53842_1252_1_917 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (Nat.add ec53842_1252_1_1386 ec53842_1252_1_1256) ec53842_1252_1_3043 ec53842_1252_1_917 (Nat.mul (nat_lit 10) ec53842_1252_1_1127) (Nat.mul (nat_lit 7) ec53842_1252_1_752) (ec53842_1252_1_5160 ec53842_1252_1_2813 ec53842_1252_1_1127 (nat_lit 10) (ec53842_1252_1_5036 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5065 ec53842_1252_1_576 ec53842_1252_1_752 (nat_lit 7) (ec53842_1252_1_5047 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5049 ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_1386 ec53842_1252_1_1256 (ec53842_1252_1_5065 ec53842_1252_1_2813 ec53842_1252_1_1155 (nat_lit 100) (ec53842_1252_1_5047 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5160 ec53842_1252_1_576 ec53842_1252_1_709 (nat_lit 70) (ec53842_1252_1_5036 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_1252_1_11633 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4553 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4553 ι ec_h0) (ec53842_1252_1_794 (ec53842_1252_1_5788 ι ec_h0) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4553 ι ec_h0) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_6286 ι ec_h0)) (ec53842_1252_1_6303 ι ec_h0 ec53842_1252_1_85 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_1697 (ec53842_1252_1_6289 ι ec_h0)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_6286 ι ec_h0) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_6286 ι ec_h0) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_6286 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_6286 ι ec_h0)) (ec53842_1252_1_6293 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9852 ι ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_6286 ι ec_h0) ec53842_1252_1_965 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_6286 ι ec_h0) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_6303 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9852 ι ec_h0))) (ec53842_1252_1_6293 ι ec_h0 ec53842_1252_1_85 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_1697 (ec53842_1252_1_6289 ι ec_h0)) (ec53842_1252_1_4820 ι ec_h0 ec53842_1252_1_576 (ec53842_1252_1_4674 ι ec_h0 ec53842_1252_1_960 (ec53842_1252_1_3788 ι ec_h0) (ec53842_1252_1_4698 ι ec_h0))).1)))

private theorem ec53842_1252_1_11689 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE ec53842_1252_1_914 (ec53842_1252_1_4553 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1061 (ec53842_1252_1_7414 ι ec_h0) ec53842_1252_1_5748 ec53842_1252_1_914 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_1426 ec53842_1252_1_1929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_7812 ι ec_h0) ec53842_1252_1_576 ec53842_1252_1_1236 (nat_lit 2097152) (ec53842_1252_1_7807 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_11092 ι ec_h0))) (ec53842_1252_1_7802 ι ec_h0 ec53842_1252_1_346 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_4299 (ec53842_1252_1_7801 ι ec_h0)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_7812 ι ec_h0) ec53842_1252_1_3365 ec53842_1252_1_3416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_7812 ι ec_h0) ec53842_1252_1_3002 Bool.false (nat_lit 1048575) (ec53842_1252_1_7839 ι ec_h0 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1508 ec53842_1252_1_1729 (ec53842_1252_1_7869 ι ec_h0 ec53842_1252_1_576 ec53842_1252_1_1229 (nat_lit 2) (ec53842_1252_1_7802 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_11092 ι ec_h0))) (ec53842_1252_1_7807 ι ec_h0 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10605 ι ec_h0)) ec53842_1252_1_6107)) (ec53842_1252_1_7839 ι ec_h0 ec53842_1252_1_2894 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_2059 ec53842_1252_1_2021 (ec53842_1252_1_7869 ι ec_h0 ec53842_1252_1_2622 ec53842_1252_1_1416 (nat_lit 1048576) (ec53842_1252_1_7802 ι ec_h0 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10605 ι ec_h0))) (ec53842_1252_1_7807 ι ec_h0 ec53842_1252_1_346 (ec53842_1252_1_4553 ι ec_h0) ec53842_1252_1_4299 (ec53842_1252_1_7801 ι ec_h0)) (ec53842_1252_1_4820 ι ec_h0 ec53842_1252_1_2622 (ec53842_1252_1_4674 ι ec_h0 ec53842_1252_1_2835 (ec53842_1252_1_870 ι ec_h0) (ec53842_1252_1_8740 ι ec_h0))).1))

private theorem ec53842_1252_1_11712 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4730 ι ec_h0

private theorem ec53842_1252_1_11729 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (y : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_558 ι ec_h0) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_558 ι ec_h0) y) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_730 ι ec_h0

private theorem ec53842_1252_1_11745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.1

private theorem ec53842_1252_1_11775 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_345 ι ec_h0

private theorem ec53842_1252_1_11779 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (ec53842_1252_1_832 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_10033 ι ec_h0

private theorem ec53842_1252_1_11780 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) n x → @LT.lt Real Real.instLT (ec53842_1252_1_4553 ι ec_h0) x :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4843 ι ec_h0

private theorem ec53842_1252_1_11783 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE ec53842_1252_1_914 (ec53842_1252_1_4553 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11689 ι ec_h0

private theorem ec53842_1252_1_11785 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4553 ι ec_h0) → @LT.lt Real Real.instLT (ec53842_1252_1_4553 ι ec_h0) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4834 ι ec_h0

private theorem ec53842_1252_1_11787 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4553 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11633 ι ec_h0

private theorem ec53842_1252_1_11791 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 (ec53842_1252_1_4553 ι ec_h0) → @LT.lt Real Real.instLT (ec53842_1252_1_4553 ι ec_h0) c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_5322 ι ec_h0

private theorem ec53842_1252_1_11798 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11745 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11843 :
    ∀ (s : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (ec53842_1252_1_239 s) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11879 :
    ∀ (d : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_239 d)

private theorem ec53842_1252_1_11925 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11798 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11927 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11925 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11993 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_558 ι ec_h0) (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_558 ι ec_h0) (ec53842_1252_1_239 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_11729 ι ec_h0 (ec53842_1252_1_239 d)

private theorem ec53842_1252_1_12229 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12263 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_11999 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11999 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_11999 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_1252_1_12313 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11895 k)).2.1

private theorem ec53842_1252_1_12380 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k)

private theorem ec53842_1252_1_12381 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12169 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12409 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12169 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_608 (ec53842_1252_1_12169 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12538 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12169 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12169 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_12169 k)).2.1

private theorem ec53842_1252_1_12552 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_11976 C c d) (ec53842_1252_1_11790 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11976 C c d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11790 ι ec_h0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_11976 C c d) (ec53842_1252_1_11790 ι ec_h0)

private theorem ec53842_1252_1_12692 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_12546 ι ec_h0 C c d)).1

private theorem ec53842_1252_1_12698 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1366 (ec53842_1252_1_12617 k)

private theorem ec53842_1252_1_12718 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1123 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1680 (ec53842_1252_1_12617 k)

private theorem ec53842_1252_1_12737 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11999 ι ec_h0 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_11999 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11999 ι ec_h0 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_11999 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11999 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_11999 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11999 ι ec_h0 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11999 ι ec_h0 d)))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_11879 d (ec53842_1252_1_11999 ι ec_h0 d)).2.2.2.2

private theorem ec53842_1252_1_12780 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1737 (ec53842_1252_1_12617 k)

private theorem ec53842_1252_1_12810 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) d t :=
  fun (k : Nat) ↦ ec53842_1252_1_1756 (ec53842_1252_1_12617 k)

private theorem ec53842_1252_1_12812 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_11999 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11999 ι ec_h0 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_11999 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11999 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_11999 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11999 ι ec_h0 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11999 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11999 ι ec_h0 d))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_12737 ι ec_h0 d).2

private theorem ec53842_1252_1_12816 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12725 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12725 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12725 k)

private theorem ec53842_1252_1_12835 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12725 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12725 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12725 k)

private theorem ec53842_1252_1_12851 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12725 k)

private theorem ec53842_1252_1_12860 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_12725 k)

private theorem ec53842_1252_1_12871 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12725 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12725 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12725 k)

private theorem ec53842_1252_1_12927 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12823 ι ec_h0 d)

private theorem ec53842_1252_1_12955 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12823 ι ec_h0 d)

private theorem ec53842_1252_1_12961 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12823 ι ec_h0 d)

private theorem ec53842_1252_1_12980 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12705 ι ec_h0 d)

private theorem ec53842_1252_1_12994 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12823 ι ec_h0 d)

private theorem ec53842_1252_1_13012 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12962 ι ec_h0 d)

private theorem ec53842_1252_1_13014 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 (ec53842_1252_1_12901 ι ec_h0 C c d) ec53842_1252_1_132 (ec53842_1252_1_12901 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_514 (ec53842_1252_1_12901 ι ec_h0 C c d)

private theorem ec53842_1252_1_13031 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12969 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12969 ι ec_h0 d)

private theorem ec53842_1252_1_13034 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12969 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12969 ι ec_h0 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12969 ι ec_h0 d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12969 ι ec_h0 d)

private theorem ec53842_1252_1_13043 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_440 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_830 (ec53842_1252_1_12971 ι ec_h0 d)

private theorem ec53842_1252_1_13048 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12962 ι ec_h0 d)

private theorem ec53842_1252_1_13053 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_854 (ec53842_1252_1_12971 ι ec_h0 d)

private theorem ec53842_1252_1_13063 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12962 ι ec_h0 d)

private theorem ec53842_1252_1_13083 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_440 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_711 (ec53842_1252_1_12971 ι ec_h0 d)

private theorem ec53842_1252_1_13088 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12962 ι ec_h0 d)

private theorem ec53842_1252_1_13121 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12969 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12969 ι ec_h0 d) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12969 ι ec_h0 d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12969 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_1252_1_13129 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13056 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13056 ι ec_h0 d)

private theorem ec53842_1252_1_13136 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) ec53842_1252_1_3858 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_1252_1_3858) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12860 k ec53842_1252_1_3858 Bool.true (nat_lit 9)

private theorem ec53842_1252_1_13160 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13093 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13093 ι ec_h0 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13093 ι ec_h0 d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13093 ι ec_h0 d)

private theorem ec53842_1252_1_13184 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13019 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13019 ι ec_h0 C c d)

private theorem ec53842_1252_1_13209 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) ec53842_1252_1_4169 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) ec53842_1252_1_2341 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) (Nat.add ec53842_1252_1_4169 ec53842_1252_1_2341) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12851 k ec53842_1252_1_4169 ec53842_1252_1_2341 Bool.true Bool.true

private theorem ec53842_1252_1_13251 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12183 C c d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12183 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12613 ι ec_h0 C c d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12183 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_623 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d)

private theorem ec53842_1252_1_13258 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_11999 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → @LE.le Real Real.instLE (ec53842_1252_1_12353 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12353 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_11999 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_11999 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_1252_1_12353 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_1252_1_13308 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12414 k) ec53842_1252_1_3988) → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945) (ec53842_1252_1_12414 k) ec53842_1252_1_3988

private theorem ec53842_1252_1_13378 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_4865 ι ec_h0 (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_4865 ι ec_h0 (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0) k (ec53842_1252_1_11927 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_13474 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13420 ι ec_h0 C c d)) ec53842_1252_1_354) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354

private theorem ec53842_1252_1_13557 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_13528 ι ec_h0 C c d)

private theorem ec53842_1252_1_13559 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_13528 ι ec_h0 C c d)

private theorem ec53842_1252_1_13565 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_13528 ι ec_h0 C c d)

private theorem ec53842_1252_1_13571 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_13528 ι ec_h0 C c d)

private theorem ec53842_1252_1_13573 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13546 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13546 ι ec_h0 C c d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13546 ι ec_h0 C c d)

private theorem ec53842_1252_1_13578 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13546 ι ec_h0 C c d)

private theorem ec53842_1252_1_13579 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13546 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13546 ι ec_h0 C c d)

private theorem ec53842_1252_1_13592 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13546 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13546 ι ec_h0 C c d)

private theorem ec53842_1252_1_13655 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11712 ι ec_h0 (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_13378 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13783 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) ec53842_1252_1_2229 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) ec53842_1252_1_5292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) (Nat.add ec53842_1252_1_2229 ec53842_1252_1_5292) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13578 ι ec_h0 C c d ec53842_1252_1_2229 ec53842_1252_1_5292 Bool.true Bool.false

private theorem ec53842_1252_1_13795 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_13831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_595 (ec53842_1252_1_12669 ι ec_h0 d) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (ec53842_1252_1_12227 ι ec_h0 d) (@instNonemptyOfInhabited (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited ι d)))

private theorem ec53842_1252_1_13836 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_13831 ι ec_h0 d).1

private theorem ec53842_1252_1_13837 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (ec53842_1252_1_13795 ι ec_h0 C c d).2.1

private theorem ec53842_1252_1_13918 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12613 ι ec_h0 C c d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12613 ι ec_h0 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12613 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_623 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d)

private theorem ec53842_1252_1_13935 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) ec53842_1252_1_715 ec53842_1252_1_5597 :=
  fun (k : Nat) ↦ ec53842_1252_1_12810 k ec53842_1252_1_715 (ec53842_1252_1_12414 k) ec53842_1252_1_5597 (ec53842_1252_1_12780 k)

private theorem ec53842_1252_1_13981 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4553 ι ec_h0) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11712 ι ec_h0 (nat_lit 1) (ec53842_1252_1_11895 k) (ec53842_1252_1_13655 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_14035 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LT.lt Real Real.instLT (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13495 ι ec_h0 d) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13495 ι ec_h0 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13495 ι ec_h0 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13495 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13495 ι ec_h0 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13495 ι ec_h0 d))))))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_12980 ι ec_h0 d (ec53842_1252_1_13495 ι ec_h0 d)).2

private theorem ec53842_1252_1_14115 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13495 ι ec_h0 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13495 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13495 ι ec_h0 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13495 ι ec_h0 d))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_14035 ι ec_h0 d).2.2.2.2

private theorem ec53842_1252_1_14159 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d) ec53842_1252_1_519 (ec53842_1252_1_12170 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12927 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_11999 ι ec_h0 d) (ec53842_1252_1_12170 ι ec_h0 d) (ec53842_1252_1_12994 ι ec_h0 d)

private theorem ec53842_1252_1_14198 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) ec53842_1252_1_519 ec53842_1252_1_3107 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13063 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_3107 (ec53842_1252_1_13012 ι ec_h0 d)

private theorem ec53842_1252_1_14212 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) ec53842_1252_1_120 ec53842_1252_1_1360 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_808 (ec53842_1252_1_12971 ι ec_h0 d) ec53842_1252_1_120 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1360 (ec53842_1252_1_13053 ι ec_h0 d)

private theorem ec53842_1252_1_14214 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1315 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_4053 (ec53842_1252_1_13836 ι ec_h0 d)

private theorem ec53842_1252_1_14308 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) ec53842_1252_1_406 ec53842_1252_1_3148 :=
  fun (k : Nat) ↦ ec53842_1252_1_12810 k ec53842_1252_1_406 ec53842_1252_1_2813 ec53842_1252_1_3148 (ec53842_1252_1_13935 k)

private theorem ec53842_1252_1_14389 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_14378 ι ec_h0 C c d)

private theorem ec53842_1252_1_14398 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d)) k s → @LE.le Real Real.instLE x y :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1282 (ec53842_1252_1_14378 ι ec_h0 C c d)

private theorem ec53842_1252_1_14400 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_14378 ι ec_h0 C c d)

private theorem ec53842_1252_1_14403 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_14378 ι ec_h0 C c d)

private theorem ec53842_1252_1_14417 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_14378 ι ec_h0 C c d)

private theorem ec53842_1252_1_14430 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14412 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_14412 ι ec_h0 C c d)

private theorem ec53842_1252_1_14433 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14412 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14412 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14412 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14412 ι ec_h0 C c d)

private theorem ec53842_1252_1_14440 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14412 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14412 ι ec_h0 C c d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14412 ι ec_h0 C c d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_14412 ι ec_h0 C c d)

private theorem ec53842_1252_1_14452 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14412 ι ec_h0 C c d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14412 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_14412 ι ec_h0 C c d)

private theorem ec53842_1252_1_14467 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14412 ι ec_h0 C c d) ec53842_1252_1_4249 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14412 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14412 ι ec_h0 C c d) (Nat.add ec53842_1252_1_4249 l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14433 ι ec_h0 C c d ec53842_1252_1_4249

private theorem ec53842_1252_1_14549 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11785 ι ec_h0 (ec53842_1252_1_12169 k) (ec53842_1252_1_11787 ι ec_h0) (ec53842_1252_1_11780 ι ec_h0 (nat_lit 1) (ec53842_1252_1_12169 k) (ec53842_1252_1_13981 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14570 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_4553 ι ec_h0) (ec53842_1252_1_12414 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11780 ι ec_h0 (nat_lit 0) (ec53842_1252_1_12414 k) (ec53842_1252_1_11712 ι ec_h0 (nat_lit 0) (ec53842_1252_1_12169 k) (ec53842_1252_1_13981 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14596 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12313 k (ec53842_1252_1_12229 k (ec53842_1252_1_11785 ι ec_h0 (ec53842_1252_1_11895 k) (ec53842_1252_1_11787 ι ec_h0) (ec53842_1252_1_11780 ι ec_h0 (nat_lit 2) (ec53842_1252_1_11895 k) (ec53842_1252_1_13655 ι ec_h0 C c S k genericMarker))))

private theorem ec53842_1252_1_14619 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12823 ι ec_h0 d) ec53842_1252_1_62 (ec53842_1252_1_11725 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12927 ι ec_h0 d ec53842_1252_1_62 (ec53842_1252_1_239 d) (ec53842_1252_1_11725 ι ec_h0) (ec53842_1252_1_14159 ι ec_h0 d)

private theorem ec53842_1252_1_14625 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) ec53842_1252_1_62 ec53842_1252_1_1686 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13063 ι ec_h0 d ec53842_1252_1_62 ec53842_1252_1_923 ec53842_1252_1_1686 (ec53842_1252_1_14198 ι ec_h0 d)

private theorem ec53842_1252_1_14679 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k) ec53842_1252_1_315 ec53842_1252_1_1633 :=
  fun (k : Nat) ↦ ec53842_1252_1_12810 k ec53842_1252_1_315 ec53842_1252_1_984 ec53842_1252_1_1633 (ec53842_1252_1_14308 k)

private theorem ec53842_1252_1_14735 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_13024 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13571 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_13024 ι ec_h0 C c d) (ec53842_1252_1_13565 ι ec_h0 C c d)

private theorem ec53842_1252_1_14737 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d)) (ec53842_1252_1_12183 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13559 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_13024 ι ec_h0 C c d) (ec53842_1252_1_13565 ι ec_h0 C c d)

private theorem ec53842_1252_1_14813 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13580 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_13580 ι ec_h0 C c d) (ec53842_1252_1_13613 ι ec_h0 C c d) (ec53842_1252_1_13540 ι ec_h0 C c d)

private theorem ec53842_1252_1_14903 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12705 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_623 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_14214 ι ec_h0 d)

private theorem ec53842_1252_1_14906 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 (nat_lit 1)) :=
  fun (k : Nat) ↦ ec53842_1252_1_12698 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_14679 k)

private theorem ec53842_1252_1_15198 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12613 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13557 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_11725 ι ec_h0) (ec53842_1252_1_14735 ι ec_h0 C c d)

private theorem ec53842_1252_1_15211 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_11725 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13571 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_11725 ι ec_h0) (ec53842_1252_1_14735 ι ec_h0 C c d)

private theorem ec53842_1252_1_15292 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_1252_1_1909) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12860 k ec53842_1252_1_1909 Bool.true (nat_lit 20971071) (ec53842_1252_1_12816 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1585 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12725 k)) (ec53842_1252_1_14906 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15294 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12183 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) (Nat.add (nat_lit 0) ec53842_1252_1_2012) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13546 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12183 C c d) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_13579 ι ec_h0 C c d) (ec53842_1252_1_14737 ι ec_h0 C c d)

private theorem ec53842_1252_1_15316 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d)) (ec53842_1252_1_11760 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13559 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_11760 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15211 ι ec_h0 C c d)

private theorem ec53842_1252_1_15395 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d)) (ec53842_1252_1_12705 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14400 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14055 ι ec_h0 C c d) (ec53842_1252_1_14403 ι ec_h0 C c d)

private theorem ec53842_1252_1_15399 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_14055 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14417 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14055 ι ec_h0 C c d) (ec53842_1252_1_14403 ι ec_h0 C c d)

private theorem ec53842_1252_1_15404 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) (Nat.add ec53842_1252_1_1982 ec53842_1252_1_2467) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12816 k ec53842_1252_1_914 (ec53842_1252_1_12414 k) ec53842_1252_1_1982 ec53842_1252_1_2467 (ec53842_1252_1_12835 k ec53842_1252_1_576 ec53842_1252_1_1491 (nat_lit 2097152) (ec53842_1252_1_12718 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_14679 k))) (ec53842_1252_1_12698 k ec53842_1252_1_715 (ec53842_1252_1_12414 k) ec53842_1252_1_5597 (ec53842_1252_1_12780 k))

private theorem ec53842_1252_1_15450 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13528 ι ec_h0 C c d)) ec53842_1252_1_6330 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_13528 ι ec_h0 C c d) ec53842_1252_1_6330 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_1565 (ec53842_1252_1_13592 ι ec_h0 C c d) (ec53842_1252_1_15198 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15551 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_361 (ec53842_1252_1_12901 ι ec_h0 C c d) ec53842_1252_1_748 (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_538 (nat_lit 0) (ec53842_1252_1_438 (ec53842_1252_1_12901 ι ec_h0 C c d) (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_13014 ι ec_h0 C c d)) (ec53842_1252_1_13184 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13019 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_481 (ec53842_1252_1_13184 ι ec_h0 C c d) (ec53842_1252_1_497 (ec53842_1252_1_12901 ι ec_h0 C c d) (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_13014 ι ec_h0 C c d)) (ec53842_1252_1_12692 ι ec_h0 C c d))

private theorem ec53842_1252_1_15605 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_12617 k)) (Nat.add ec53842_1252_1_5728 ec53842_1252_1_5499) Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1639 (ec53842_1252_1_12617 k) (Nat.add ec53842_1252_1_5728 ec53842_1252_1_5499) ec53842_1252_1_3988 (ec53842_1252_1_12414 k) (Nat.add ec53842_1252_1_1907 ec53842_1252_1_2513) ec53842_1252_1_2404 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_12725 k) ec53842_1252_1_984 ec53842_1252_1_3063 ec53842_1252_1_1907 ec53842_1252_1_2513 (ec53842_1252_1_12698 k ec53842_1252_1_315 ec53842_1252_1_984 ec53842_1252_1_1633 (ec53842_1252_1_14308 k)) (ec53842_1252_1_12871 k ec53842_1252_1_2813 ec53842_1252_1_2180 (nat_lit 64) (ec53842_1252_1_12698 k ec53842_1252_1_406 ec53842_1252_1_2813 ec53842_1252_1_3148 (ec53842_1252_1_13935 k)))) (ec53842_1252_1_12718 k ec53842_1252_1_715 (ec53842_1252_1_12414 k) ec53842_1252_1_5597 (ec53842_1252_1_12780 k)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15716 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d)) (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14400 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_13637 ι ec_h0 C c d) (ec53842_1252_1_15399 ι ec_h0 C c d)

private theorem ec53842_1252_1_15719 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_13637 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14417 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_13637 ι ec_h0 C c d) (ec53842_1252_1_15399 ι ec_h0 C c d)

private theorem ec53842_1252_1_15789 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4274 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15792 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15795 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15796 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15797 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15798 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15801 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15802 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15803 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15806 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15808 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15813 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) ec53842_1252_1_576 ec53842_1252_1_4360 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_4360) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15808 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_4360

private theorem ec53842_1252_1_15826 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (ec53842_1252_1_11916 d) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11916 d) y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15797 ι ec_h0 C c k d s (ec53842_1252_1_11916 d)

private theorem ec53842_1252_1_15874 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15875 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5132 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15878 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5132 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15879 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15881 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15882 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15883 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15885 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15888 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15890 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15891 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15892 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15893 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15898 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_576 ec53842_1252_1_5209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_5209) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15883 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_5209

private theorem ec53842_1252_1_15924 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14378 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14389 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_13535 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15719 ι ec_h0 C c d)

private theorem ec53842_1252_1_15943 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) ec53842_1252_1_5499 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12725 k) (Nat.add ec53842_1252_1_5728 ec53842_1252_1_5499) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12851 k ec53842_1252_1_5728 ec53842_1252_1_5499 Bool.true Bool.true (ec53842_1252_1_12851 k ec53842_1252_1_2557 ec53842_1252_1_4172 Bool.false Bool.true (ec53842_1252_1_12860 k ec53842_1252_1_2325 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12725 k) ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1894 (nat_lit 0) (ec53842_1252_1_12718 k ec53842_1252_1_315 ec53842_1252_1_984 ec53842_1252_1_1633 (ec53842_1252_1_14308 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12725 k)) ec53842_1252_1_1829)) (ec53842_1252_1_12860 k ec53842_1252_1_3899 Bool.true (nat_lit 63) (ec53842_1252_1_12816 k ec53842_1252_1_3043 ec53842_1252_1_917 ec53842_1252_1_2529 ec53842_1252_1_2069 (ec53842_1252_1_12835 k ec53842_1252_1_2813 ec53842_1252_1_2245 (nat_lit 10) (ec53842_1252_1_12718 k ec53842_1252_1_406 ec53842_1252_1_2813 ec53842_1252_1_3148 (ec53842_1252_1_13935 k))) (ec53842_1252_1_12871 k ec53842_1252_1_576 ec53842_1252_1_1585 (nat_lit 7) (ec53842_1252_1_14906 k)) ec53842_1252_1_11549)))

private theorem ec53842_1252_1_16019 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) (Nat.add ec53842_1252_1_3065 ec53842_1252_1_1732) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_13546 ι ec_h0 C c d) (ec53842_1252_1_12633 ι ec_h0 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_3065 ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_13546 ι ec_h0 C c d) (ec53842_1252_1_12183 C c d) (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_1832 ec53842_1252_1_1097 (ec53842_1252_1_13557 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_13024 ι ec_h0 C c d) (ec53842_1252_1_13565 ι ec_h0 C c d)) (ec53842_1252_1_13557 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_11760 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15211 ι ec_h0 C c d))) (ec53842_1252_1_13559 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_11725 ι ec_h0) (ec53842_1252_1_14735 ι ec_h0 C c d)) (ec53842_1252_1_12552 ι ec_h0 C c d)

private theorem ec53842_1252_1_16158 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11999 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1282 (ec53842_1252_1_12823 ι ec_h0 d) ec53842_1252_1_6205 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11999 ι ec_h0 d) (nat_lit 0) ec53842_1252_1_1832 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12969 ι ec_h0 d)) (ec53842_1252_1_12961 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_11999 ι ec_h0 d) (ec53842_1252_1_12170 ι ec_h0 d) (ec53842_1252_1_12994 ι ec_h0 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_13034 ι ec_h0 d ec53842_1252_1_1546 ec53842_1252_1_5382 Bool.false Bool.false (ec53842_1252_1_13121 ι ec_h0 d (ec53842_1252_1_11760 ι ec_h0) (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_13031 ι ec_h0 d) (ec53842_1252_1_12955 ι ec_h0 d (nat_lit 1) (ec53842_1252_1_11760 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14619 ι ec_h0 d)) (ec53842_1252_1_11775 ι ec_h0)) (ec53842_1252_1_13034 ι ec_h0 d ec53842_1252_1_1970 ec53842_1252_1_4187 Bool.false Bool.false (ec53842_1252_1_13121 ι ec_h0 d (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_13031 ι ec_h0 d) (ec53842_1252_1_12955 ι ec_h0 d ec53842_1252_1_62 (ec53842_1252_1_239 d) (ec53842_1252_1_11725 ι ec_h0) (ec53842_1252_1_14159 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12969 ι ec_h0 d) (ec53842_1252_1_11972 ι ec_h0 d) (ec53842_1252_1_11999 ι ec_h0 d) ec53842_1252_1_2803 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12969 ι ec_h0 d) (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_239 d) ec53842_1252_1_1097 ec53842_1252_1_1565 (ec53842_1252_1_12961 ι ec_h0 d (nat_lit 1) (ec53842_1252_1_11760 ι ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14619 ι ec_h0 d)) (ec53842_1252_1_12961 ι ec_h0 d ec53842_1252_1_62 (ec53842_1252_1_239 d) (ec53842_1252_1_11725 ι ec_h0) (ec53842_1252_1_14159 ι ec_h0 d))) (ec53842_1252_1_12955 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_11999 ι ec_h0 d) (ec53842_1252_1_12170 ι ec_h0 d) (ec53842_1252_1_12994 ι ec_h0 d)) (ec53842_1252_1_11993 ι ec_h0 d))))

private theorem ec53842_1252_1_16181 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13546 ι ec_h0 C c d) (Nat.add ec53842_1252_1_1546 ec53842_1252_1_4315) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13578 ι ec_h0 C c d ec53842_1252_1_1546 ec53842_1252_1_4315 Bool.false Bool.false (ec53842_1252_1_13573 ι ec_h0 C c d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11760 ι ec_h0) (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_13579 ι ec_h0 C c d) (ec53842_1252_1_15316 ι ec_h0 C c d) (ec53842_1252_1_11775 ι ec_h0)) (ec53842_1252_1_16019 ι ec_h0 C c d)

private theorem ec53842_1252_1_16252 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_4123 (ec53842_1252_1_15768 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_4123 (ec53842_1252_1_12330 ι ec_h0 d) (ec53842_1252_1_15768 ι ec_h0 C c k d s) (ec53842_1252_1_15792 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16286 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1282 (ec53842_1252_1_13528 ι ec_h0 C c d) (Nat.add ec53842_1252_1_4315 ec53842_1252_1_1773) (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_2012 ec53842_1252_1_1565 (ec53842_1252_1_14737 ι ec_h0 C c d) (ec53842_1252_1_15198 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_13578 ι ec_h0 C c d ec53842_1252_1_4315 ec53842_1252_1_1773 Bool.false Bool.false (ec53842_1252_1_16019 ι ec_h0 C c d) (ec53842_1252_1_13573 ι ec_h0 C c d (ec53842_1252_1_11792 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1146 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_13546 ι ec_h0 C c d) (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_1146 (ec53842_1252_1_15316 ι ec_h0 C c d)) (ec53842_1252_1_13592 ι ec_h0 C c d) (ec53842_1252_1_11779 ι ec_h0)))

private theorem ec53842_1252_1_16287 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_4976 (ec53842_1252_1_15855 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_4976 (ec53842_1252_1_12330 ι ec_h0 d) (ec53842_1252_1_15855 ι ec_h0 C c k d s) (ec53842_1252_1_15879 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16297 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12849 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_750 (ec53842_1252_1_12971 ι ec_h0 d) ec53842_1252_1_3494 (ec53842_1252_1_12849 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1122 (nat_lit 0) (ec53842_1252_1_13043 ι ec_h0 d ec53842_1252_1_120 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1360 (ec53842_1252_1_13053 ι ec_h0 d)) (ec53842_1252_1_13129 ι ec_h0 d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13056 ι ec_h0 d) ec53842_1252_1_2461 ec53842_1252_1_1172 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13056 ι ec_h0 d) ec53842_1252_1_576 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_756 ec53842_1252_1_1037 (ec53842_1252_1_13043 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec53842_1252_1_14212 ι ec_h0 d)) (ec53842_1252_1_13083 ι ec_h0 d ec53842_1252_1_120 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1360 (ec53842_1252_1_13053 ι ec_h0 d)) (ec53842_1252_1_1282 (ec53842_1252_1_12962 ι ec_h0 d) (ec53842_1252_1_2107 ec53842_1252_1_4254) ec53842_1252_1_576 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1146 ec53842_1252_1_1832 (ec53842_1252_1_13088 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14625 ι ec_h0 d)) (ec53842_1252_1_13048 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_3107 (ec53842_1252_1_13012 ι ec_h0 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13093 ι ec_h0 d) ec53842_1252_1_1970 ec53842_1252_1_4254 Bool.false Bool.false (ec53842_1252_1_13160 ι ec_h0 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 (nat_lit 0) ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13093 ι ec_h0 d)) (ec53842_1252_1_13088 ι ec_h0 d ec53842_1252_1_62 ec53842_1252_1_923 ec53842_1252_1_1686 (ec53842_1252_1_14198 ι ec_h0 d)) ec53842_1252_1_4053) (ec53842_1252_1_13160 ι ec_h0 d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_923 ec53842_1252_1_576) (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_2789 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_13093 ι ec_h0 d) ec53842_1252_1_923 ec53842_1252_1_576 ec53842_1252_1_1565 ec53842_1252_1_1097 (ec53842_1252_1_13048 ι ec_h0 d ec53842_1252_1_62 ec53842_1252_1_923 ec53842_1252_1_1686 (ec53842_1252_1_14198 ι ec_h0 d)) (ec53842_1252_1_13048 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14625 ι ec_h0 d))) (ec53842_1252_1_13088 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_3107 (ec53842_1252_1_13012 ι ec_h0 d)) (ec53842_1252_1_13831 ι ec_h0 d).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13056 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_741 (ec53842_1252_1_13129 ι ec_h0 d) (ec53842_1252_1_13083 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec53842_1252_1_14212 ι ec_h0 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec53842_1252_1_16298 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14412 ι ec_h0 C c d) (Nat.add ec53842_1252_1_3221 ec53842_1252_1_1146) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_14412 ι ec_h0 C c d) (ec53842_1252_1_13558 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_3221 ec53842_1252_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_14412 ι ec_h0 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1565 ec53842_1252_1_1832 (ec53842_1252_1_14389 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_13637 ι ec_h0 C c d) (ec53842_1252_1_15399 ι ec_h0 C c d)) (ec53842_1252_1_14389 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14055 ι ec_h0 C c d) (ec53842_1252_1_14403 ι ec_h0 C c d))) (ec53842_1252_1_14400 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_13535 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15719 ι ec_h0 C c d)) (ec53842_1252_1_13474 ι ec_h0 C c d)

private theorem ec53842_1252_1_16345 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12381 k (ec53842_1252_1_13308 k (ec53842_1252_1_12409 k (ec53842_1252_1_14549 ι ec_h0 C c S k genericMarker)) (ec53842_1252_1_15605 k (ec53842_1252_1_15943 k (ec53842_1252_1_13209 k (ec53842_1252_1_13136 k (ec53842_1252_1_15404 k (ec53842_1252_1_11791 ι ec_h0 (ec53842_1252_1_12414 k) (ec53842_1252_1_11783 ι ec_h0) (ec53842_1252_1_14570 ι ec_h0 C c S k genericMarker)))) (ec53842_1252_1_15292 k)))))

private theorem ec53842_1252_1_16406 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) (ec53842_1252_1_11916 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274 ec53842_1252_1_3945) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_3945 (ec53842_1252_1_11916 d) (ec53842_1252_1_15737 ι ec_h0 C c k d s) (ec53842_1252_1_16252 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16407 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_3945 (ec53842_1252_1_15737 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_3945 (ec53842_1252_1_11916 d) (ec53842_1252_1_15737 ι ec_h0 C c k d s) (ec53842_1252_1_16252 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16440 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_4819 (ec53842_1252_1_15827 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_4819 (ec53842_1252_1_11916 d) (ec53842_1252_1_15827 ι ec_h0 C c k d s) (ec53842_1252_1_16287 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16477 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_3745 (ec53842_1252_1_15680 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_3745 (ec53842_1252_1_12583 ι ec_h0 d) (ec53842_1252_1_15680 ι ec_h0 C c k d s) (ec53842_1252_1_16407 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16496 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_4616 (ec53842_1252_1_15782 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_4616 (ec53842_1252_1_12583 ι ec_h0 d) (ec53842_1252_1_15782 ι ec_h0 C c k d s) (ec53842_1252_1_16440 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16516 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14903 ι ec_h0 C c d (ec53842_1252_1_14398 ι ec_h0 C c d (ec53842_1252_1_4327 ec53842_1252_1_1932) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_2012 ec53842_1252_1_1097 (ec53842_1252_1_15395 ι ec_h0 C c d) (ec53842_1252_1_15924 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_14467 ι ec_h0 C c d ec53842_1252_1_1932 Bool.false Bool.false (ec53842_1252_1_16298 ι ec_h0 C c d) (ec53842_1252_1_14440 ι ec_h0 C c d (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1732 (nat_lit 0) (ec53842_1252_1_14452 ι ec_h0 C c d (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_1732 (ec53842_1252_1_15716 ι ec_h0 C c d)) (ec53842_1252_1_14430 ι ec_h0 C c d) (ec53842_1252_1_15551 ι ec_h0 C c d))))

private theorem ec53842_1252_1_16522 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_3525 (ec53842_1252_1_15598 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_3525 (ec53842_1252_1_13604 ι ec_h0 C c d) (ec53842_1252_1_15598 ι ec_h0 C c k d s) (ec53842_1252_1_16477 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16523 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) (ec53842_1252_1_13604 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274 ec53842_1252_1_3525) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_3525 (ec53842_1252_1_13604 ι ec_h0 C c d) (ec53842_1252_1_15598 ι ec_h0 C c k d s) (ec53842_1252_1_16477 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16538 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)) (ec53842_1252_1_11999 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5132 ec53842_1252_1_4485) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_4485 (ec53842_1252_1_11999 ι ec_h0 d) (ec53842_1252_1_15745 ι ec_h0 C c k d s) (ec53842_1252_1_16496 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16539 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_4485 (ec53842_1252_1_15745 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_4485 (ec53842_1252_1_11999 ι ec_h0 d) (ec53842_1252_1_15745 ι ec_h0 C c k d s) (ec53842_1252_1_16496 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16549 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_3357 (ec53842_1252_1_15462 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_3357 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_15462 ι ec_h0 C c k d s) (ec53842_1252_1_16522 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16553 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14398 ι ec_h0 C c d ec53842_1252_1_5485 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_1732 ec53842_1252_1_1097 (ec53842_1252_1_15716 ι ec_h0 C c d) (ec53842_1252_1_15924 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_14467 ι ec_h0 C c d ec53842_1252_1_2157 Bool.false Bool.false (ec53842_1252_1_16298 ι ec_h0 C c d) (ec53842_1252_1_14440 ι ec_h0 C c d (ec53842_1252_1_12849 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2012 (nat_lit 0) (ec53842_1252_1_14452 ι ec_h0 C c d (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_2012 (ec53842_1252_1_15395 ι ec_h0 C c d)) (ec53842_1252_1_14430 ι ec_h0 C c d) (ec53842_1252_1_16297 ι ec_h0 d)))

private theorem ec53842_1252_1_16574 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_4281 (ec53842_1252_1_15736 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_4281 (ec53842_1252_1_239 d) (ec53842_1252_1_15736 ι ec_h0 C c k d s) (ec53842_1252_1_16539 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16579 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_2965 (ec53842_1252_1_15435 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_2965 (ec53842_1252_1_12197 C d) (ec53842_1252_1_15435 ι ec_h0 C c k d s) (ec53842_1252_1_16549 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16608 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_4128 (ec53842_1252_1_15626 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_4128 (ec53842_1252_1_13604 ι ec_h0 C c d) (ec53842_1252_1_15626 ι ec_h0 C c k d s) (ec53842_1252_1_16574 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16609 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)) (ec53842_1252_1_13604 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5132 ec53842_1252_1_4128) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_4128 (ec53842_1252_1_13604 ι ec_h0 C c d) (ec53842_1252_1_15626 ι ec_h0 C c k d s) (ec53842_1252_1_16574 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16610 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_2758 (ec53842_1252_1_15327 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_2758 (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_15327 ι ec_h0 C c k d s) (ec53842_1252_1_16579 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16630 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_2644 (ec53842_1252_1_15298 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_2644 (ec53842_1252_1_12429 C c d) (ec53842_1252_1_15298 ι ec_h0 C c k d s) (ec53842_1252_1_16610 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16636 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_3892 (ec53842_1252_1_15532 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_3892 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_15532 ι ec_h0 C c k d s) (ec53842_1252_1_16608 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16650 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_2506 (ec53842_1252_1_15243 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_2506 (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_15243 ι ec_h0 C c k d s) (ec53842_1252_1_16630 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16664 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_3701 (ec53842_1252_1_15473 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_3701 (ec53842_1252_1_12197 C d) (ec53842_1252_1_15473 ι ec_h0 C c k d s) (ec53842_1252_1_16636 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16669 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_2316 (ec53842_1252_1_15134 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_2316 (ec53842_1252_1_12821 ι ec_h0 C c d) (ec53842_1252_1_15134 ι ec_h0 C c k d s) (ec53842_1252_1_16650 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16682 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_3552 (ec53842_1252_1_15401 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_3552 (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_15401 ι ec_h0 C c k d s) (ec53842_1252_1_16664 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16688 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_2065 (ec53842_1252_1_14486 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_2065 (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14486 ι ec_h0 C c k d s) (ec53842_1252_1_16669 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16702 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_1443 (ec53842_1252_1_13629 k s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_1443 (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_13629 k s) (ec53842_1252_1_16688 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16707 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_3208 (ec53842_1252_1_15335 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_3208 (ec53842_1252_1_12429 C c d) (ec53842_1252_1_15335 ι ec_h0 C c k d s) (ec53842_1252_1_16682 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16717 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_1264 (ec53842_1252_1_13134 k s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_1264 (ec53842_1252_1_12169 k) (ec53842_1252_1_13134 k s) (ec53842_1252_1_16702 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16727 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_2935 (ec53842_1252_1_15288 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_2935 (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_15288 ι ec_h0 C c k d s) (ec53842_1252_1_16707 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16731 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_827 (ec53842_1252_1_12433 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_827 (ec53842_1252_1_11878 s) (ec53842_1252_1_12433 k) (ec53842_1252_1_16717 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16742 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_424 ec53842_1252_1_4372 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_424 (ec53842_1252_1_11895 k) ec53842_1252_1_4372 (ec53842_1252_1_16731 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16747 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_2818 (ec53842_1252_1_15227 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_2818 (ec53842_1252_1_12821 ι ec_h0 C c d) (ec53842_1252_1_15227 ι ec_h0 C c k d s) (ec53842_1252_1_16727 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16755 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_58 ec53842_1252_1_1748 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15793 ι ec_h0 C c k d s ec53842_1252_1_58 ec53842_1252_1_2813 ec53842_1252_1_1748 (ec53842_1252_1_16742 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16759 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_2671 (ec53842_1252_1_14736 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_2671 (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14736 ι ec_h0 C c k d s) (ec53842_1252_1_16747 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16760 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15795 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 169249614746048084468043740)) (ec53842_1252_1_16755 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16761 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_1252_1_2813) (Nat.mul (nat_lit 1) ec53842_1252_1_4535) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15808 ι ec_h0 C c k d s ec53842_1252_1_2813 ec53842_1252_1_4535 (nat_lit 1) (ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_58 ec53842_1252_1_2813 ec53842_1252_1_1748 (ec53842_1252_1_16742 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16771 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_2417 (ec53842_1252_1_14117 ι ec_h0 k s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_2417 (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_14117 ι ec_h0 k s) (ec53842_1252_1_16759 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16780 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_2139 (ec53842_1252_1_13713 ι ec_h0 k s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_2139 (ec53842_1252_1_12414 k) (ec53842_1252_1_13713 ι ec_h0 k s) (ec53842_1252_1_16771 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16784 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_1874 (ec53842_1252_1_13401 ι ec_h0 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_1874 (ec53842_1252_1_11878 s) (ec53842_1252_1_13401 ι ec_h0 k) (ec53842_1252_1_16780 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16792 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_1431 (ec53842_1252_1_12667 ι ec_h0 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_1431 (ec53842_1252_1_12169 k) (ec53842_1252_1_12667 ι ec_h0 k) (ec53842_1252_1_16784 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)) (ec53842_1252_1_12169 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5132 ec53842_1252_1_1431) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_1431 (ec53842_1252_1_12169 k) (ec53842_1252_1_12667 ι ec_h0 k) (ec53842_1252_1_16784 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16798 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_1135 (ec53842_1252_1_11737 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_1135 (ec53842_1252_1_11895 k) (ec53842_1252_1_11737 ι ec_h0) (ec53842_1252_1_16792 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16803 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_792 (ec53842_1252_1_11716 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_792 (ec53842_1252_1_11761 ι ec_h0) (ec53842_1252_1_11716 ι ec_h0) (ec53842_1252_1_16798 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_526 (ec53842_1252_1_11732 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_526 ec53842_1252_1_2813 (ec53842_1252_1_11732 ι ec_h0) (ec53842_1252_1_16803 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16810 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_56 ec53842_1252_1_1412 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15874 ι ec_h0 C c k d s ec53842_1252_1_56 (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_1412 (ec53842_1252_1_16807 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16813 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5132 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15875 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 217780714829400616626524188132486102384640)) (ec53842_1252_1_16810 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16818 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_5209) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15898 ι ec_h0 C c k d s (nat_lit 1048576) (ec53842_1252_1_16813 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16823 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12197 C d) (ec53842_1252_1_12429 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7044 ec53842_1252_1_6861) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15890 ι ec_h0 C c k d s (ec53842_1252_1_12197 C d) (ec53842_1252_1_12429 C c d) ec53842_1252_1_7044 ec53842_1252_1_6861 (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_3701 (ec53842_1252_1_12197 C d) (ec53842_1252_1_15473 ι ec_h0 C c k d s) (ec53842_1252_1_16636 ι ec_h0 C c k d s)) (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_3208 (ec53842_1252_1_12429 C c d) (ec53842_1252_1_15335 ι ec_h0 C c k d s) (ec53842_1252_1_16682 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16825 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 54445178707350154106454163632121483100159)) ec53842_1252_1_5451) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_5451 Bool.true (nat_lit 54445178707350154106454163632121483100159) (ec53842_1252_1_15881 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_5209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_15880 ι ec_h0 C c k d s)) (ec53842_1252_1_16813 ι ec_h0 C c k d s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_16857 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_8385 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5592 ec53842_1252_1_8385) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s ec53842_1252_1_5592 ec53842_1252_1_8385 Bool.true Bool.true (ec53842_1252_1_16825 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16914 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_13591 ι ec_h0 d)) (Nat.add ec53842_1252_1_6712 ec53842_1252_1_6964) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15891 ι ec_h0 C c k d s (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_13591 ι ec_h0 d) ec53842_1252_1_6712 ec53842_1252_1_6964 (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_2935 (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_15288 ι ec_h0 C c k d s) (ec53842_1252_1_16707 ι ec_h0 C c k d s)) (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_3552 (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_15401 ι ec_h0 C c k d s) (ec53842_1252_1_16664 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16925 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_11878 s) (ec53842_1252_1_14045 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4953 ec53842_1252_1_5419) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15806 ι ec_h0 C c k d s (ec53842_1252_1_11878 s) (ec53842_1252_1_14045 ι ec_h0 d) ec53842_1252_1_4953 ec53842_1252_1_5419 (ec53842_1252_1_15789 ι ec_h0 C c k d s ec53842_1252_1_827 (ec53842_1252_1_11878 s) (ec53842_1252_1_12433 k) (ec53842_1252_1_16717 ι ec_h0 C c k d s)) (ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_2065 (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14486 ι ec_h0 C c k d s) (ec53842_1252_1_16669 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16929 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12583 ι ec_h0 d) ec53842_1252_1_2947) (Nat.add ec53842_1252_1_7580 ec53842_1252_1_5665) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15891 ι ec_h0 C c k d s (ec53842_1252_1_12583 ι ec_h0 d) ec53842_1252_1_2947 ec53842_1252_1_7580 ec53842_1252_1_5665 (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_4616 (ec53842_1252_1_12583 ι ec_h0 d) (ec53842_1252_1_15782 ι ec_h0 C c k d s) (ec53842_1252_1_16440 ι ec_h0 C c k d s)) (ec53842_1252_1_15883 ι ec_h0 C c k d s ec53842_1252_1_2813 ec53842_1252_1_5515 (nat_lit 1) (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_526 ec53842_1252_1_2813 (ec53842_1252_1_11732 ι ec_h0) (ec53842_1252_1_16803 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_16932 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_13694 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7137 ec53842_1252_1_6319) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15893 ι ec_h0 C c k d s (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_13659 ι ec_h0 C c d) ec53842_1252_1_7137 ec53842_1252_1_6319 (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_3892 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_15532 ι ec_h0 C c k d s) (ec53842_1252_1_16608 ι ec_h0 C c k d s)) (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_2417 (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_14117 ι ec_h0 k s) (ec53842_1252_1_16759 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_16943 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7137 ec53842_1252_1_6319) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16932 ι ec_h0 C c k d s (ec53842_1252_1_14813 ι ec_h0 C c d)

private theorem ec53842_1252_1_16972 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec53842_1252_1_9251) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_9251 Bool.false (nat_lit 11258999068426239) (ec53842_1252_1_16943 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16987 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6692 ec53842_1252_1_7273) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15890 ι ec_h0 C c k d s (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_13604 ι ec_h0 C c d) ec53842_1252_1_6692 ec53842_1252_1_7273 (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_2935 (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_15288 ι ec_h0 C c k d s) (ec53842_1252_1_16707 ι ec_h0 C c k d s)) (ec53842_1252_1_16609 ι ec_h0 C c k d s) (ec53842_1252_1_16516 ι ec_h0 C c d)

private theorem ec53842_1252_1_16997 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12429 C c d) (ec53842_1252_1_12821 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6821 ec53842_1252_1_6588) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15890 ι ec_h0 C c k d s (ec53842_1252_1_12429 C c d) (ec53842_1252_1_12821 ι ec_h0 C c d) ec53842_1252_1_6821 ec53842_1252_1_6588 (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_3208 (ec53842_1252_1_12429 C c d) (ec53842_1252_1_15335 ι ec_h0 C c k d s) (ec53842_1252_1_16682 ι ec_h0 C c k d s)) (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_2818 (ec53842_1252_1_12821 ι ec_h0 C c d) (ec53842_1252_1_15227 ι ec_h0 C c k d s) (ec53842_1252_1_16727 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17002 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_9574 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9307 ec53842_1252_1_9574) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s ec53842_1252_1_9307 ec53842_1252_1_9574 Bool.false Bool.false (ec53842_1252_1_16972 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17019 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec53842_1252_1_9379) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_9379 Bool.false (nat_lit 56294995342131199) (ec53842_1252_1_16987 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17045 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11999 ι ec_h0 d) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7504 ec53842_1252_1_5339) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15891 ι ec_h0 C c k d s (ec53842_1252_1_11999 ι ec_h0 d) ec53842_1252_1_965 ec53842_1252_1_7504 ec53842_1252_1_5339 (ec53842_1252_1_16538 ι ec_h0 C c k d s) (ec53842_1252_1_16818 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17053 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_12845 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5946 ec53842_1252_1_8443) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15802 ι ec_h0 C c k d s (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_12845 ι ec_h0 d) ec53842_1252_1_5946 ec53842_1252_1_8443 (ec53842_1252_1_15789 ι ec_h0 C c k d s ec53842_1252_1_2758 (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_15327 ι ec_h0 C c k d s) (ec53842_1252_1_16579 ι ec_h0 C c k d s)) (ec53842_1252_1_15797 ι ec_h0 C c k d s (ec53842_1252_1_12583 ι ec_h0 d) ec53842_1252_1_2947 ec53842_1252_1_6514 ec53842_1252_1_4726 (ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_3745 (ec53842_1252_1_12583 ι ec_h0 d) (ec53842_1252_1_15680 ι ec_h0 C c k d s) (ec53842_1252_1_16407 ι ec_h0 C c k d s)) (ec53842_1252_1_16761 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17070 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4559 ec53842_1252_1_5134) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15806 ι ec_h0 C c k d s ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_4559 ec53842_1252_1_5134 (ec53842_1252_1_15798 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_4404 (nat_lit 18446744073709551616) (ec53842_1252_1_15789 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 169249614746048084468043740)) (ec53842_1252_1_16755 ι ec_h0 C c k d s))) (ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_1264 (ec53842_1252_1_12169 k) (ec53842_1252_1_13134 k s) (ec53842_1252_1_16702 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17097 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_4757 ec53842_1252_1_4551) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15797 ι ec_h0 C c k d s (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_4757 ec53842_1252_1_4551 (ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_424 (ec53842_1252_1_11895 k) ec53842_1252_1_4372 (ec53842_1252_1_16731 ι ec_h0 C c k d s)) (ec53842_1252_1_15813 ι ec_h0 C c k d s (nat_lit 1048576) (ec53842_1252_1_16760 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17114 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14121 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5360 ec53842_1252_1_8546) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15803 ι ec_h0 C c k d s (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14121 ι ec_h0 d) ec53842_1252_1_5360 ec53842_1252_1_8546 (ec53842_1252_1_15789 ι ec_h0 C c k d s ec53842_1252_1_2065 (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14486 ι ec_h0 C c k d s) (ec53842_1252_1_16669 ι ec_h0 C c k d s)) (ec53842_1252_1_15797 ι ec_h0 C c k d s (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_13591 ι ec_h0 d) ec53842_1252_1_5721 ec53842_1252_1_5903 (ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_2506 (ec53842_1252_1_12991 ι ec_h0 d) (ec53842_1252_1_15243 ι ec_h0 C c k d s) (ec53842_1252_1_16630 ι ec_h0 C c k d s)) (ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_2758 (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_15327 ι ec_h0 C c k d s) (ec53842_1252_1_16579 ι ec_h0 C c k d s)))

private theorem ec53842_1252_1_17132 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4559 ec53842_1252_1_5134) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17070 ι ec_h0 C c k d s (ec53842_1252_1_16345 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17133 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12330 ι ec_h0 d)) (ec53842_1252_1_12303 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7821 ec53842_1252_1_9080) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15881 ι ec_h0 C c k d s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12330 ι ec_h0 d)) (ec53842_1252_1_12303 ι ec_h0 d) ec53842_1252_1_7821 ec53842_1252_1_9080 (ec53842_1252_1_15888 ι ec_h0 C c k d s (ec53842_1252_1_12330 ι ec_h0 d) ec53842_1252_1_7778 (nat_lit 65536) (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_4976 (ec53842_1252_1_12330 ι ec_h0 d) (ec53842_1252_1_15855 ι ec_h0 C c k d s) (ec53842_1252_1_15879 ι ec_h0 C c k d s))) (ec53842_1252_1_17045 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17138 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3016 ec53842_1252_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4743 ec53842_1252_1_4663) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15806 ι ec_h0 C c k d s ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_4743 ec53842_1252_1_4663 (ec53842_1252_1_15798 ι ec_h0 C c k d s ec53842_1252_1_2813 ec53842_1252_1_4633 (nat_lit 100) (ec53842_1252_1_15789 ι ec_h0 C c k d s ec53842_1252_1_58 ec53842_1252_1_2813 ec53842_1252_1_1748 (ec53842_1252_1_16742 ι ec_h0 C c k d s))) (ec53842_1252_1_15813 ι ec_h0 C c k d s (nat_lit 70) (ec53842_1252_1_16760 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17139 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_4743 ec53842_1252_1_4663) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17138 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_1252_1_17152 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 2293759)) ec53842_1252_1_7564) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15801 ι ec_h0 C c k d s ec53842_1252_1_7564 Bool.true (nat_lit 2293759) (ec53842_1252_1_17132 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17159 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) ec53842_1252_1_8569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7425 ec53842_1252_1_8569) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15796 ι ec_h0 C c k d s ec53842_1252_1_7425 ec53842_1252_1_8569 Bool.true Bool.false (ec53842_1252_1_17139 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17183 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7821 ec53842_1252_1_9080) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17133 ι ec_h0 C c k d s ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11999 ι ec_h0 d)).2.1 (ec53842_1252_1_16158 ι ec_h0 d))

private theorem ec53842_1252_1_17185 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_11878 s) (ec53842_1252_1_14045 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6096 ec53842_1252_1_6449) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15881 ι ec_h0 C c k d s (ec53842_1252_1_11878 s) (ec53842_1252_1_14045 ι ec_h0 d) ec53842_1252_1_6096 ec53842_1252_1_6449 (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_1874 (ec53842_1252_1_11878 s) (ec53842_1252_1_13401 ι ec_h0 k) (ec53842_1252_1_16780 ι ec_h0 C c k d s)) (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_2671 (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14736 ι ec_h0 C c k d s) (ec53842_1252_1_16747 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17200 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec53842_1252_1_10369) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_10369 Bool.true (nat_lit 858993459199) (ec53842_1252_1_17183 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17220 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_8991 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10392 ec53842_1252_1_8991) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s ec53842_1252_1_10392 ec53842_1252_1_8991 Bool.true Bool.true (ec53842_1252_1_17200 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17304 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_11761 ι ec_h0) (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5702 ec53842_1252_1_6189) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15881 ι ec_h0 C c k d s (ec53842_1252_1_11761 ι ec_h0) (ec53842_1252_1_12414 k) ec53842_1252_1_5702 ec53842_1252_1_6189 (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_792 (ec53842_1252_1_11761 ι ec_h0) (ec53842_1252_1_11716 ι ec_h0) (ec53842_1252_1_16798 ι ec_h0 C c k d s)) (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_2139 (ec53842_1252_1_12414 k) (ec53842_1252_1_13713 ι ec_h0 k s) (ec53842_1252_1_16771 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17314 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5702 ec53842_1252_1_6189) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17304 ι ec_h0 C c k d s (ec53842_1252_1_14570 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17329 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1638399)) ec53842_1252_1_8618) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_8618 Bool.true (nat_lit 1638399) (ec53842_1252_1_17314 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17338 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_12845 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6921 ec53842_1252_1_9187) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15890 ι ec_h0 C c k d s (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_12845 ι ec_h0 d) ec53842_1252_1_6921 ec53842_1252_1_9187 (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_3552 (ec53842_1252_1_13591 ι ec_h0 d) (ec53842_1252_1_15401 ι ec_h0 C c k d s) (ec53842_1252_1_16664 ι ec_h0 C c k d s)) (ec53842_1252_1_16929 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17343 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_10859 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8741 ec53842_1252_1_10859) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s ec53842_1252_1_8741 ec53842_1252_1_10859 Bool.true Bool.false (ec53842_1252_1_17329 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17393 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12169 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_5923 ec53842_1252_1_5339) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15891 ι ec_h0 C c k d s (ec53842_1252_1_12169 k) ec53842_1252_1_965 ec53842_1252_1_5923 ec53842_1252_1_5339 (ec53842_1252_1_16793 ι ec_h0 C c k d s) (ec53842_1252_1_16818 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17394 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5362 ec53842_1252_1_5923) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15881 ι ec_h0 C c k d s ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_5362 ec53842_1252_1_5923 (ec53842_1252_1_15888 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_5233 (nat_lit 18446744073709551616) (ec53842_1252_1_15878 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 217780714829400616626524188132486102384640)) (ec53842_1252_1_16810 ι ec_h0 C c k d s))) (ec53842_1252_1_16793 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17401 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14121 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6466 ec53842_1252_1_9271) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15892 ι ec_h0 C c k d s (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14121 ι ec_h0 d) ec53842_1252_1_6466 ec53842_1252_1_9271 (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_2671 (ec53842_1252_1_14045 ι ec_h0 d) (ec53842_1252_1_14736 ι ec_h0 C c k d s) (ec53842_1252_1_16747 ι ec_h0 C c k d s)) (ec53842_1252_1_16914 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17404 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_5863 ec53842_1252_1_5339) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15891 ι ec_h0 C c k d s (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_5863 ec53842_1252_1_5339 (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_1135 (ec53842_1252_1_11895 k) (ec53842_1252_1_11737 ι ec_h0) (ec53842_1252_1_16792 ι ec_h0 C c k d s)) (ec53842_1252_1_16818 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17434 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5362 ec53842_1252_1_5923) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17394 ι ec_h0 C c k d s (ec53842_1252_1_16345 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17441 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3016 ec53842_1252_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5714 ec53842_1252_1_5463) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15881 ι ec_h0 C c k d s ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_5714 ec53842_1252_1_5463 (ec53842_1252_1_15888 ι ec_h0 C c k d s ec53842_1252_1_2813 ec53842_1252_1_5502 (nat_lit 100) (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_526 ec53842_1252_1_2813 (ec53842_1252_1_11732 ι ec_h0) (ec53842_1252_1_16803 ι ec_h0 C c k d s))) (ec53842_1252_1_15898 ι ec_h0 C c k d s (nat_lit 70) (ec53842_1252_1_16813 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17442 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5714 ec53842_1252_1_5463) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17441 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_1252_1_17444 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 2951479051793528258534)) ec53842_1252_1_8439) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_8439 Bool.true (nat_lit 2951479051793528258534) (ec53842_1252_1_17434 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17452 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 562949953421311)) ec53842_1252_1_8242) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_8242 Bool.true (nat_lit 562949953421311) (ec53842_1252_1_17442 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17459 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_9417 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8512 ec53842_1252_1_9417) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s ec53842_1252_1_8512 ec53842_1252_1_9417 Bool.true Bool.false (ec53842_1252_1_17444 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17467 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5275 ec53842_1252_1_7361) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15806 ι ec_h0 C c k d s (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_5275 ec53842_1252_1_7361 (ec53842_1252_1_15798 ι ec_h0 C c k d s (ec53842_1252_1_12169 k) ec53842_1252_1_5052 (nat_lit 65536) (ec53842_1252_1_15789 ι ec_h0 C c k d s ec53842_1252_1_1264 (ec53842_1252_1_12169 k) (ec53842_1252_1_13134 k s) (ec53842_1252_1_16702 ι ec_h0 C c k d s))) (ec53842_1252_1_17097 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17469 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5275 ec53842_1252_1_7361) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17467 ι ec_h0 C c k d s (ec53842_1252_1_14596 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17473 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 34)) ec53842_1252_1_9021) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15801 ι ec_h0 C c k d s ec53842_1252_1_9021 Bool.true (nat_lit 34) (ec53842_1252_1_17469 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17486 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) ec53842_1252_1_8037 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9073 ec53842_1252_1_8037) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15796 ι ec_h0 C c k d s ec53842_1252_1_9073 ec53842_1252_1_8037 Bool.true Bool.true (ec53842_1252_1_17473 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_17504 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9307 ec53842_1252_1_9574) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17002 ι ec_h0 C c k d s (ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_9523 Bool.false (nat_lit 11258999068426239) (ec53842_1252_1_15893 ι ec_h0 C c k d s (ec53842_1252_1_13667 ι ec_h0 C c d) (ec53842_1252_1_13694 ι ec_h0 C c d) ec53842_1252_1_7421 ec53842_1252_1_7205 (ec53842_1252_1_15888 ι ec_h0 C c k d s (ec53842_1252_1_13604 ι ec_h0 C c d) ec53842_1252_1_7313 (nat_lit 10) (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_4128 (ec53842_1252_1_13604 ι ec_h0 C c d) (ec53842_1252_1_15626 ι ec_h0 C c k d s) (ec53842_1252_1_16574 ι ec_h0 C c k d s))) (ec53842_1252_1_15875 ι ec_h0 C c k d s ec53842_1252_1_3892 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_15532 ι ec_h0 C c k d s) (ec53842_1252_1_16608 ι ec_h0 C c k d s)) (ec53842_1252_1_13837 ι ec_h0 C c d)))

private theorem ec53842_1252_1_17579 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7425 ec53842_1252_1_8569) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17159 ι ec_h0 C c k d s (ec53842_1252_1_15801 ι ec_h0 C c k d s ec53842_1252_1_8478 Bool.false (nat_lit 14) (ec53842_1252_1_15807 ι ec_h0 C c k d s (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_13659 ι ec_h0 C c d) ec53842_1252_1_6245 ec53842_1252_1_5261 (ec53842_1252_1_15789 ι ec_h0 C c k d s ec53842_1252_1_3357 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_15462 ι ec_h0 C c k d s) (ec53842_1252_1_16522 ι ec_h0 C c k d s)) (ec53842_1252_1_15795 ι ec_h0 C c k d s ec53842_1252_1_1443 (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_13629 k s) (ec53842_1252_1_16688 ι ec_h0 C c k d s)) (ec53842_1252_1_14813 ι ec_h0 C c d)))

private theorem ec53842_1252_1_17935 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12608 k) (ec53842_1252_1_12417 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6370 ec53842_1252_1_8432) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15881 ι ec_h0 C c k d s (ec53842_1252_1_12608 k) (ec53842_1252_1_12417 k) ec53842_1252_1_6370 ec53842_1252_1_8432 (ec53842_1252_1_15888 ι ec_h0 C c k d s (ec53842_1252_1_12414 k) ec53842_1252_1_6175 (nat_lit 65536) (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_2139 (ec53842_1252_1_12414 k) (ec53842_1252_1_13713 ι ec_h0 k s) (ec53842_1252_1_16771 ι ec_h0 C c k d s))) (ec53842_1252_1_17393 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17942 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6370 ec53842_1252_1_8432) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17935 ι ec_h0 C c k d s (ec53842_1252_1_12538 k (ec53842_1252_1_12380 k (ec53842_1252_1_14549 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_17969 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_9750) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_9750 Bool.true (nat_lit 24) (ec53842_1252_1_17942 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18011 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6140 ec53842_1252_1_8356) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15881 ι ec_h0 C c k d s (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_6140 ec53842_1252_1_8356 (ec53842_1252_1_15888 ι ec_h0 C c k d s (ec53842_1252_1_12169 k) ec53842_1252_1_5976 (nat_lit 65536) (ec53842_1252_1_15878 ι ec_h0 C c k d s ec53842_1252_1_1431 (ec53842_1252_1_12169 k) (ec53842_1252_1_12667 ι ec_h0 k) (ec53842_1252_1_16784 ι ec_h0 C c k d s))) (ec53842_1252_1_17404 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18019 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6140 ec53842_1252_1_8356) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18011 ι ec_h0 C c k d s (ec53842_1252_1_14596 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_18040 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 45035996273704959)) ec53842_1252_1_9632) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s ec53842_1252_1_9632 Bool.true (nat_lit 45035996273704959) (ec53842_1252_1_18019 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18067 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_9796 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9690 ec53842_1252_1_9796) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s ec53842_1252_1_9690 ec53842_1252_1_9796 Bool.true Bool.true (ec53842_1252_1_18040 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18199 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_5592 ec53842_1252_1_8385) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16857 ι ec_h0 C c k d s (ec53842_1252_1_17452 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18208 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_11162 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9529 ec53842_1252_1_11162) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s ec53842_1252_1_9529 ec53842_1252_1_11162 Bool.true Bool.true (ec53842_1252_1_18199 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18267 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8512 ec53842_1252_1_9417) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17459 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_17019 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18401 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8741 ec53842_1252_1_10859) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_17343 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_17504 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18542 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9690 ec53842_1252_1_9796) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18067 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_17969 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18645 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9529 ec53842_1252_1_11162) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18208 ι ec_h0 C c k d s (ec53842_1252_1_18401 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18648 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) ec53842_1252_1_11525 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11353 ec53842_1252_1_11525) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s ec53842_1252_1_11353 ec53842_1252_1_11525 Bool.true Bool.true (ec53842_1252_1_18645 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_19172 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7948 ec53842_1252_1_7707) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_19148_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_17152 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_19173 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) ec53842_1252_1_10782 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9928 ec53842_1252_1_10782) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15796 ι ec_h0 C c k d s ec53842_1252_1_9928 ec53842_1252_1_10782 Bool.true Bool.false (ec53842_1252_1_19172 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19185 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8942 ec53842_1252_1_10643) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_19157_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_18267 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_19604 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13495 ι ec_h0 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12705 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13495 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_13495 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13495 ι ec_h0 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13495 ι ec_h0 d))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_14115 ι ec_h0 d

private theorem ec53842_1252_1_19636 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_3357 (ec53842_1252_1_15462 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16549 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19639 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15796 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19645 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4274 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15789 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19646 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) (ec53842_1252_1_11916 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274 ec53842_1252_1_3945) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16406 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19647 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5132 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15878 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19648 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169249614746048084468043740) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169249614746048084468043740) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 169249614746048084468043740) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15795 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19651 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_2758 (ec53842_1252_1_15327 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16610 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19652 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15885 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19653 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 217780714829400616626524188132486102384640) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 217780714829400616626524188132486102384640) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 217780714829400616626524188132486102384640) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5132 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15875 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19654 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15802 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19655 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (ec53842_1252_1_11916 d) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15790 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11916 d) y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15826 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19656 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s)) → @LT.lt Real Real.instLT (ec53842_1252_1_239 s) (ec53842_1252_1_19619 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (h : Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_1252_1_19619 ι ec_h0 d) (ec53842_1252_1_239 s) h

private theorem ec53842_1252_1_19657 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15790 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15801 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19658 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15880 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15890 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19659 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15792 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19661 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s)) (ec53842_1252_1_13604 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4274 ec53842_1252_1_3525) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16523 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19662 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) ec53842_1252_1_2506 (ec53842_1252_1_15243 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16650 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19663 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15880 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15882 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19664 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) ec53842_1252_1_4976 (ec53842_1252_1_15855 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16287 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19665 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19619 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (h : Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s))) ↦ ec53842_1252_1_11843 s (ec53842_1252_1_19619 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules s).1 (ec53842_1252_1_19656 ι ec_h0 d s h)

private theorem ec53842_1252_1_19666 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13495 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_13495 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (h : Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s))) ↦ (ec53842_1252_1_19604 ι ec_h0 d).2.2.2.2.2.1 (ec53842_1252_1_19665 ι ec_h0 d s h)

private theorem ec53842_1252_1_19676 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12183 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s))) ↦ ec53842_1252_1_13251 ι ec_h0 C c d (ec53842_1252_1_19675_s841 ι ec_h0 C c S k genericMarker d s hs h) (ec53842_1252_1_16286 ι ec_h0 C c d)

private theorem ec53842_1252_1_19677 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12613 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s))) ↦ ec53842_1252_1_13918 ι ec_h0 C c d (ec53842_1252_1_15450 ι ec_h0 C c d (ec53842_1252_1_13783 ι ec_h0 C c d (ec53842_1252_1_15294 ι ec_h0 C c d (ec53842_1252_1_19675_s841 ι ec_h0 C c S k genericMarker d s hs h)) (ec53842_1252_1_16181 ι ec_h0 C c d))) (ec53842_1252_1_16553 ι ec_h0 C c d)

private theorem ec53842_1252_1_19678 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s)) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 169249614746048084468043740) ec53842_1252_1_4274 (ec53842_1252_1_15786 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11536 ec53842_1252_1_11558) (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_11536 ec53842_1252_1_11558 Bool.true Bool.true (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_11151 ec53842_1252_1_11375 Bool.true Bool.true (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_10367 ec53842_1252_1_10052 Bool.true Bool.true (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_9915 ec53842_1252_1_4861 Bool.false Bool.true (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_9867 Bool.false (nat_lit 49) (ec53842_1252_1_19654 ι ec_h0 C c k d s (ec53842_1252_1_19600 ι ec_h0 d) (ec53842_1252_1_11967 d ec53842_1252_1_2947) ec53842_1252_1_6723 ec53842_1252_1_8466 (ec53842_1252_1_19645 ι ec_h0 C c k d s ec53842_1252_1_4123 (ec53842_1252_1_19600 ι ec_h0 d) (ec53842_1252_1_19644 ι ec_h0 C c k d s) (ec53842_1252_1_19659 ι ec_h0 C c k d s)) (ec53842_1252_1_19655 ι ec_h0 C c k d s ec53842_1252_1_2947 ec53842_1252_1_6617 ec53842_1252_1_4726 (ec53842_1252_1_19646 ι ec_h0 C c k d s) (ec53842_1252_1_16761 ι ec_h0 C c k d s)) (ec53842_1252_1_593 (ec53842_1252_1_19610 ι ec_h0 d) (ec53842_1252_1_239 d) (ec53842_1252_1_12263 ι ec_h0 d (ec53842_1252_1_13258 ι ec_h0 d ((ec53842_1252_1_12812 ι ec_h0 d).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_19669_s841 ι ec_h0 C c S k genericMarker d s hs h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 217780714829400616626524188132486102384640) ec53842_1252_1_5132 (ec53842_1252_1_15873 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11618 ec53842_1252_1_11638) (ec53842_1252_1_19610 ι ec_h0 d) (ec53842_1252_1_11869 d) ec53842_1252_1_7504 (Nat.mul (nat_lit 2) ec53842_1252_1_7386) (ec53842_1252_1_16538 ι ec_h0 C c k d s) (ec53842_1252_1_15888 ι ec_h0 C c k d s (ec53842_1252_1_239 d) ec53842_1252_1_7386 (nat_lit 2) (ec53842_1252_1_19647 ι ec_h0 C c k d s ec53842_1252_1_4281 (ec53842_1252_1_239 d) (ec53842_1252_1_15736 ι ec_h0 C c k d s) (ec53842_1252_1_16539 ι ec_h0 C c k d s))) (nat_lit 858993459199) (@Eq.refl Bool Bool.true) Bool.true (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_11618 ec53842_1252_1_11638 Bool.true Bool.true (ec53842_1252_1_18648 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18689_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_10256 ec53842_1252_1_10986 Bool.false Bool.true (ec53842_1252_1_19652 ι ec_h0 C c k d s ec53842_1252_1_10231 Bool.false (nat_lit 56294995342131199) (ec53842_1252_1_17401 ι ec_h0 C c k d s (ec53842_1252_1_19666 ι ec_h0 d s h))) (ec53842_1252_1_18542 ι ec_h0 C c S k genericMarker d s)))) (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_11448 ec53842_1252_1_11551 Bool.true Bool.false (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_11023 ec53842_1252_1_11105 Bool.true Bool.true (ec53842_1252_1_17220 ι ec_h0 C c k d s (ec53842_1252_1_19652 ι ec_h0 C c k d s ec53842_1252_1_8925 Bool.true (nat_lit 56294995342131199) (ec53842_1252_1_17185 ι ec_h0 C c k d s (ec53842_1252_1_19667_s841 ι ec_h0 C c S k genericMarker d s hs h)))) (ec53842_1252_1_19185 ι ec_h0 C c S k genericMarker d s hs)) (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_11388 ec53842_1252_1_11211 Bool.false Bool.false (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_10286 ec53842_1252_1_11146 Bool.false Bool.false (ec53842_1252_1_19652 ι ec_h0 C c k d s ec53842_1252_1_10261 Bool.false (nat_lit 56294995342131199) (ec53842_1252_1_17338 ι ec_h0 C c k d s (ec53842_1252_1_19668_s841 ι ec_h0 C c S k genericMarker d s hs h))) (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_10667 ec53842_1252_1_9396 Bool.false Bool.false (ec53842_1252_1_19652 ι ec_h0 C c k d s ec53842_1252_1_10642 Bool.false (nat_lit 56294995342131199) (ec53842_1252_1_15892 ι ec_h0 C c k d s (ec53842_1252_1_19612 ι ec_h0 d) (ec53842_1252_1_19616 ι ec_h0 d) ec53842_1252_1_7540 ec53842_1252_1_9847 (ec53842_1252_1_19647 ι ec_h0 C c k d s ec53842_1252_1_4616 (ec53842_1252_1_19612 ι ec_h0 d) (ec53842_1252_1_15782 ι ec_h0 C c k d s) (ec53842_1252_1_16440 ι ec_h0 C c k d s)) (ec53842_1252_1_15891 ι ec_h0 C c k d s (ec53842_1252_1_11916 d) (ec53842_1252_1_19600 ι ec_h0 d) ec53842_1252_1_7669 ec53842_1252_1_7758 (ec53842_1252_1_19653 ι ec_h0 C c k d s ec53842_1252_1_4819 (ec53842_1252_1_11916 d) (ec53842_1252_1_19642 ι ec_h0 C c k d s) (ec53842_1252_1_19664 ι ec_h0 C c k d s)) (ec53842_1252_1_19653 ι ec_h0 C c k d s ec53842_1252_1_4976 (ec53842_1252_1_19600 ι ec_h0 d) (ec53842_1252_1_15855 ι ec_h0 C c k d s) (ec53842_1252_1_15879 ι ec_h0 C c k d s))) (ec53842_1252_1_19670_s841 ι ec_h0 C c S k genericMarker d s hs h))) (ec53842_1252_1_19652 ι ec_h0 C c k d s ec53842_1252_1_9348 Bool.false (nat_lit 56294995342131199) (ec53842_1252_1_19658 ι ec_h0 C c k d s (ec53842_1252_1_19633 ι ec_h0 C c d) (ec53842_1252_1_19634 ι ec_h0 C c d) ec53842_1252_1_6604 ec53842_1252_1_7273 (ec53842_1252_1_19647 ι ec_h0 C c k d s ec53842_1252_1_2818 (ec53842_1252_1_19633 ι ec_h0 C c d) (ec53842_1252_1_15227 ι ec_h0 C c k d s) (ec53842_1252_1_16727 ι ec_h0 C c k d s)) (ec53842_1252_1_16609 ι ec_h0 C c k d s) (ec53842_1252_1_19677 ι ec_h0 C c S k genericMarker d s hs h))))) (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_9259 ec53842_1252_1_10898 Bool.false Bool.false (ec53842_1252_1_19652 ι ec_h0 C c k d s ec53842_1252_1_9198 Bool.false (nat_lit 56294995342131199) (ec53842_1252_1_16997 ι ec_h0 C c k d s (ec53842_1252_1_19676 ι ec_h0 C c S k genericMarker d s hs h))) (ec53842_1252_1_19663 ι ec_h0 C c k d s ec53842_1252_1_9388 ec53842_1252_1_9651 Bool.false Bool.false (ec53842_1252_1_19652 ι ec_h0 C c k d s ec53842_1252_1_9359 Bool.false (nat_lit 56294995342131199) (ec53842_1252_1_16823 ι ec_h0 C c k d s (ec53842_1252_1_19674_s841 ι ec_h0 C c S k genericMarker d s hs h))) (ec53842_1252_1_19652 ι ec_h0 C c k d s ec53842_1252_1_9593 Bool.false (nat_lit 56294995342131199) (ec53842_1252_1_19658 ι ec_h0 C c k d s (ec53842_1252_1_11916 d) (ec53842_1252_1_19599 C d) ec53842_1252_1_7658 ec53842_1252_1_7038 (ec53842_1252_1_19647 ι ec_h0 C c k d s ec53842_1252_1_4819 (ec53842_1252_1_11916 d) (ec53842_1252_1_19642 ι ec_h0 C c k d s) (ec53842_1252_1_19664 ι ec_h0 C c k d s)) (ec53842_1252_1_19653 ι ec_h0 C c k d s ec53842_1252_1_3701 (ec53842_1252_1_19599 C d) (ec53842_1252_1_15473 ι ec_h0 C c k d s) (ec53842_1252_1_16636 ι ec_h0 C c k d s)) (ec53842_1252_1_19672_s841 ι ec_h0 C c S k genericMarker d s hs h)))))))))))) (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_4579 Bool.true (nat_lit 42312403686512021078015929) (ec53842_1252_1_15806 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_4360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_15790 ι ec_h0 C c k d s)) (ec53842_1252_1_16760 ι ec_h0 C c k d s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_1252_1_17579 ι ec_h0 C c k d s)) (ec53842_1252_1_18464_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_9614 ec53842_1252_1_10397 Bool.false Bool.true (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_9566 Bool.false (nat_lit 49) (ec53842_1252_1_17114 ι ec_h0 C c k d s (ec53842_1252_1_19666 ι ec_h0 d s h))) (ec53842_1252_1_17486 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_7928 Bool.true (nat_lit 49) (ec53842_1252_1_16925 ι ec_h0 C c k d s (ec53842_1252_1_19667_s841 ι ec_h0 C c S k genericMarker d s hs h))))))) (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_11225 ec53842_1252_1_11418 Bool.true Bool.false (ec53842_1252_1_19173 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_8792 ec53842_1252_1_9696 Bool.false Bool.false (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_8680 Bool.false (nat_lit 49) (ec53842_1252_1_19654 ι ec_h0 C c k d s (ec53842_1252_1_19603 ι ec_h0 d) (ec53842_1252_1_19634 ι ec_h0 C c d) ec53842_1252_1_5673 ec53842_1252_1_6379 (ec53842_1252_1_19645 ι ec_h0 C c k d s ec53842_1252_1_2506 (ec53842_1252_1_19603 ι ec_h0 d) (ec53842_1252_1_15243 ι ec_h0 C c k d s) (ec53842_1252_1_16630 ι ec_h0 C c k d s)) (ec53842_1252_1_19661 ι ec_h0 C c k d s) (ec53842_1252_1_16516 ι ec_h0 C c d))) (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_9634 Bool.false (nat_lit 49) (ec53842_1252_1_17053 ι ec_h0 C c k d s (ec53842_1252_1_19668_s841 ι ec_h0 C c S k genericMarker d s hs h))))) (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_10926 ec53842_1252_1_11029 Bool.false Bool.false (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_10210 ec53842_1252_1_8732 Bool.false Bool.false (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_10168 Bool.false (nat_lit 49) (ec53842_1252_1_15803 ι ec_h0 C c k d s (ec53842_1252_1_19612 ι ec_h0 d) (ec53842_1252_1_19616 ι ec_h0 d) ec53842_1252_1_6523 ec53842_1252_1_9166 (ec53842_1252_1_19645 ι ec_h0 C c k d s ec53842_1252_1_3745 (ec53842_1252_1_19612 ι ec_h0 d) (ec53842_1252_1_15680 ι ec_h0 C c k d s) (ec53842_1252_1_16407 ι ec_h0 C c k d s)) (ec53842_1252_1_19655 ι ec_h0 C c k d s (ec53842_1252_1_19600 ι ec_h0 d) ec53842_1252_1_6617 ec53842_1252_1_6753 (ec53842_1252_1_19646 ι ec_h0 C c k d s) (ec53842_1252_1_19648 ι ec_h0 C c k d s ec53842_1252_1_4123 (ec53842_1252_1_19600 ι ec_h0 d) (ec53842_1252_1_19644 ι ec_h0 C c k d s) (ec53842_1252_1_19659 ι ec_h0 C c k d s))) (ec53842_1252_1_19670_s841 ι ec_h0 C c S k genericMarker d s hs h))) (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_8622 Bool.false (nat_lit 99) (ec53842_1252_1_19654 ι ec_h0 C c k d s (ec53842_1252_1_19633 ι ec_h0 C c d) (ec53842_1252_1_19634 ι ec_h0 C c d) ec53842_1252_1_5504 ec53842_1252_1_6379 (ec53842_1252_1_19645 ι ec_h0 C c k d s ec53842_1252_1_2316 (ec53842_1252_1_19633 ι ec_h0 C c d) (ec53842_1252_1_19640 ι ec_h0 C c k d s) (ec53842_1252_1_19662 ι ec_h0 C c k d s)) (ec53842_1252_1_19661 ι ec_h0 C c k d s) (ec53842_1252_1_19677 ι ec_h0 C c S k genericMarker d s hs h)))) (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_8510 ec53842_1252_1_10548 Bool.false Bool.false (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_8402 Bool.false (nat_lit 99) (ec53842_1252_1_19654 ι ec_h0 C c k d s (ec53842_1252_1_19618 C c d) (ec53842_1252_1_19633 ι ec_h0 C c d) ec53842_1252_1_5815 ec53842_1252_1_5508 (ec53842_1252_1_19645 ι ec_h0 C c k d s ec53842_1252_1_2644 (ec53842_1252_1_19618 C c d) (ec53842_1252_1_19637 ι ec_h0 C c k d s) (ec53842_1252_1_19651 ι ec_h0 C c k d s)) (ec53842_1252_1_19648 ι ec_h0 C c k d s ec53842_1252_1_2316 (ec53842_1252_1_19633 ι ec_h0 C c d) (ec53842_1252_1_19640 ι ec_h0 C c k d s) (ec53842_1252_1_19662 ι ec_h0 C c k d s)) (ec53842_1252_1_19676 ι ec_h0 C c S k genericMarker d s hs h))) (ec53842_1252_1_19639 ι ec_h0 C c k d s ec53842_1252_1_8730 ec53842_1252_1_9027 Bool.false Bool.false (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_8624 Bool.false (nat_lit 99) (ec53842_1252_1_19654 ι ec_h0 C c k d s (ec53842_1252_1_19599 C d) (ec53842_1252_1_19618 C c d) ec53842_1252_1_6105 ec53842_1252_1_5794 (ec53842_1252_1_19645 ι ec_h0 C c k d s ec53842_1252_1_2965 (ec53842_1252_1_19599 C d) (ec53842_1252_1_19643 ι ec_h0 C c k d s) (ec53842_1252_1_19636 ι ec_h0 C c k d s)) (ec53842_1252_1_19648 ι ec_h0 C c k d s ec53842_1252_1_2644 (ec53842_1252_1_19618 C c d) (ec53842_1252_1_19637 ι ec_h0 C c k d s) (ec53842_1252_1_19651 ι ec_h0 C c k d s)) (ec53842_1252_1_19674_s841 ι ec_h0 C c S k genericMarker d s hs h))) (ec53842_1252_1_19657 ι ec_h0 C c k d s ec53842_1252_1_8958 Bool.false (nat_lit 99) (ec53842_1252_1_19654 ι ec_h0 C c k d s (ec53842_1252_1_11916 d) (ec53842_1252_1_19599 C d) ec53842_1252_1_6562 ec53842_1252_1_6077 (ec53842_1252_1_19645 ι ec_h0 C c k d s ec53842_1252_1_3945 (ec53842_1252_1_11916 d) (ec53842_1252_1_15737 ι ec_h0 C c k d s) (ec53842_1252_1_16252 ι ec_h0 C c k d s)) (ec53842_1252_1_19648 ι ec_h0 C c k d s ec53842_1252_1_2965 (ec53842_1252_1_19599 C d) (ec53842_1252_1_19643 ι ec_h0 C c k d s) (ec53842_1252_1_19636 ι ec_h0 C c k d s)) (ec53842_1252_1_19672_s841 ι ec_h0 C c S k genericMarker d s hs h)))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_19679 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ @Classical.byContradiction (ec53842_1252_1_261 (ec53842_1252_1_13992 ι ec_h0 d) (ec53842_1252_1_239 s)) (ec53842_1252_1_19678 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19680_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ec53842_1252_1_261 (ec53842_1252_1_12853 ι ec_h0 d (ec53842_1252_1_12949 ι ec_h0 d (ec53842_1252_1_12089 ι ec_h0 d))) (ec53842_1252_1_239 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ @id (ec53842_1252_1_261 (ec53842_1252_1_12853 ι ec_h0 d (ec53842_1252_1_12949 ι ec_h0 d (ec53842_1252_1_12089 ι ec_h0 d))) (ec53842_1252_1_239 s)) (ec53842_1252_1_19679 ι ec_h0 C c S k genericMarker d s hs)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19680_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19680_s841_oai
