-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.family_height_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:07:40.792002+00:00
-- url     : https://prove2.me/submissions/3e124e66-cc7a-4628-b935-1ecad55cd15c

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
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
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
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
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
import Theorems.hex_86.hex_c2.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bit_size_s841
import Theorems.hex_b3.hex_b7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_charge_floor_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841
import Theorems.hex_9c.hex_44.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_recipe_length_s841
import Theorems.hex_4f.hex_ff.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_toll_to_quota_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

attribute [local instance] primes_fact

section
variable (p : Option Nat.Primes)

lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

end

end

end OAI.NumberTheory.Transcendence.Arith
end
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
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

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

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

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

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Chain
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composable chains of rectangular matrices, first acts first

`msteps A n` is `A (n-1) * ... * A 0`; the intermediate dimensions may vary.
See `Near.msteps` for approximation given size and precision budgets.

For the useful special case of square matrices we also give versions
for the product of a mapped list (first acts last).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

section list

variable {K : Type*}

variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}

variable [NormedField K]

theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]

end list

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Tensor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor products of approximations

* Exact rank multiplicativity.
* First-order estimates via telescoping. For both binary and finite tensor
  products, relative rank costs (normed by width) add. In the presence of
  small unrestricted-rank errors, require size bounds on one side only.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)
open scoped Kronecker

variable {K : Type*}

/-! ## Supplement: lossless ultrametric estimates -/

variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}

namespace MatSmall

theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))

theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))

end MatSmall

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma smul (hx : VecSmall r x) {a : K} (ha : ‖a‖ ≤ exp s) : VecSmall (s+r) (a • x) :=
  fun i => norm_mul_le_exp ha (hx i)

lemma signed (hx : VecSmall r x) (b : Bool) : VecSmall r (Layout.signed b x) := by
  cases b
  · exact hx
  · exact hx.neg

end VecSmall

namespace Layout

variable {n : ℕ}

variable [NeZero n]

variable {e : Layout}

lemma box_bound (hr : 0 ≤ r) (x : Box r) : ‖x.val‖ ≤ exp (r+1) := by
  have h := abs_le.mpr (Finset.mem_Icc.mp x.property)
  change |(x.val : ℝ)| ≤ _
  apply le_trans (b := (⌈exp r⌉ : ℝ))
  · exact_mod_cast h
  · rw [Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
    linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]

lemma carry_bound (x : e.Carry) : ‖x.val‖ ≤ exp (5 * e.s + 1) :=
  box_bound (by positivity) x

end Layout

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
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

lemma small_elim {x : I → K} {y : J → K} (hx : VecSmall a x) (hy : VecSmall a y) :
    VecSmall a (Sum.elim x y) := by
  rintro (i | j)
  · exact hx _
  · exact hy _

lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

lemma small_cols {A : Matrix I U K} {B : Matrix I V K}
    (ha : MatSmall a A) (hb : MatSmall a B) : MatSmall a (Matrix.fromCols A B) := by
  rintro _ (_|_)
  · exact ha _ _
  · exact hb _ _

variable [DecidableEq S]

lemma small_copied {A : Matrix (I × V) (I × U) K}
    (h : MatSmall a A) : MatSmall a (copied (S := S) A) := by
  intro i j
  rw [copied, of_apply]
  split
  · exact h _ _
  · exact small_z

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

lemma Fee.int (hδ : Fee K δ) {x : ℤ} (hx : ‖(x : ℝ)‖ ≤ exp a) :
    ‖(x : K)‖ ≤ exp (a * δ) := by
  rcases hδ with rfl | ⟨rfl,h⟩
  · rw [mul_one]
    exact le_trans (by simpa [Int.norm_eq_abs] using norm_zsmul_le x (1 : K)) hx
  · simpa using IsUltrametricDist.norm_intCast_le_one K x

lemma Fee.level (e : Layout) (hδ : Fee K δ) : ‖(e.n : K)‖ ≤ exp (e.padding * δ) := by
  rw [← Int.cast_natCast]
  apply hδ.int
  simpa using e.valid.n_le.trans (Real.exp_le_exp.mpr e.padding_ge)

lemma Fee.carry (hδ : Fee K δ) (m : e.Machine K) (b i s) :
    ‖m.scanCarry b i s‖ ≤ exp (e.padding * δ) := by
  rw [Machine.scanCarry, ← Int.cast_natCast, ← Int.cast_natCast e.n,
    ← Int.cast_mul, ← Int.cast_sub]
  apply hδ.int
  push_cast
  rw [sub_eq_add_neg]
  refine le_trans (norm_add_le_exp (a := e.ℓ) (b := e.ℓ + (5*e.s + 1)) ?_ ?_) ?_
  · rw [Real.norm_natCast]
    exact (Nat.cast_le.mpr (ZMod.val_lt _).le).trans e.valid.n_le
  · rw [norm_neg]
    exact norm_mul_le_exp (by simpa using e.valid.n_le) (carry_bound _)
  · rw [max_eq_right (by linarith [e.one_le_s])]
    unfold padding; exact le_of_eq (by ring_nf)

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

namespace Machine

lemma Small.ops (h : m.Small a b) (hδ : Fee K δ) (ha : 0 ≤ a)
    (hcost : e.toll a δ ≤ c) (hb : b ≤ c) :
    m.OpBound c := by
  have ha' : a ≤ a + e.padding * δ :=
    le_add_of_nonneg_right (mul_nonneg e.padding_nonneg hδ.nonneg)
  have one {X : Type} [DecidableEq X] :
      MatSmall (a + e.padding * δ) (1 : Matrix X X K) :=
    MatSmall.one.mono (ha.trans ha')
  intro o
  cases o with
  | step => rw [op]; exact (small_copied (h.move _ _)).mono hb
  | write =>
    rw [op]; unfold writeMat
    exact small_routed _ (fun _ => (small_aff hδ ha
      (small_blocks one (small_cols .zero (h.ctl.pen.mono ha')) .zero one) .zero).mono hcost)
  | pulse =>
    rw [op]; unfold shiftMat
    exact small_routed _ (fun _ => (small_aff hδ ha one
      (small_elim (((h.eta _).signed _).mono ha') .zero)).mono hcost)
  | scan v i =>
    have hM : MatSmall (a + e.padding * δ) (m.scanM v i) := by
      intro x y
      rw [scanM, of_apply]
      split
      · exact norm_mul_le_exp (h.ctl.speed v i x) (hδ.level e)
      · exact small_z
    rw [op]; unfold scanMat readMat
    refine small_routed _ (fun s => (small_aff hδ ha
      (small_blocks one .zero hM one) (small_elim .zero ?_)).mono hcost)
    rw [add_comm]
    exact (h.ctl.speed v i).smul (hδ.carry _ _ _ _)

lemma OpBound.full (h : m.OpBound a) (hδ : Fee K δ) :
    MatSmall (e.recipe.length * (a + log (Fintype.card e.Full) * δ)) m.full := by
  rcases hδ with rfl | ⟨rfl,hu⟩
  · rw [mul_one]
    exact MatSmall.list_prod (fun _ _ => h _)
  · rw [mul_zero, add_zero]
    exact MatSmall.list_prod_ultra (fun _ _ => h _)

end Machine

/-! ## Perturbations -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_pos : 0 < e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (@And.right (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@And.right (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) h)))) ((by decide +kernel))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_pos : 0 < e.quota := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))).1 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) h))))))) ((by decide +kernel))))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_8566_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec99905_8566_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8566_1_0 e ec_h0).2

private theorem ec99905_8566_1_7 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8566_1_6 e ec_h0).1

private theorem ec99905_8566_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_15 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LE.le Real Real.instLE (ec99905_8566_1_15 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8566_1_15 e)

private theorem ec99905_8566_1_28 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8566_1_1 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8566_1_14 (ec99905_8566_1_1 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_8566_1_6 e ec_h0).2

private theorem ec99905_8566_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) ec99905_8566_1_8)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) ec99905_8566_1_8)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8566_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_15 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_15 e) → @LE.le Real Real.instLE (ec99905_8566_1_15 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8566_1_15 e) ec99905_8566_1_8) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8566_1_20 e ec99905_8566_1_8 ((by decide +kernel))).2

private theorem ec99905_8566_1_34 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8566_1_32)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8566_1_32)) ec99905_8566_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_8566_1_32

private theorem ec99905_8566_1_42 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8566_1_41 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8566_1_41 e))) (ec99905_8566_1_41 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_8566_1_41 e)

private theorem ec99905_8566_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8566_1_41 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8566_1_42 e).1

private theorem ec99905_8566_1_51 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LT.lt Real Real.instLT (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)

private theorem ec99905_8566_1_56 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_39 e) → @LE.le Real Real.instLE (ec99905_8566_1_39 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8566_1_1 e) → @LE.le Real Real.instLE (ec99905_8566_1_1 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_39 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8566_1_1 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8566_1_51 e).2.2.2.2

private theorem ec99905_8566_1_116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8566_1_39 e) (ec99905_8566_1_1 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8566_1_51 e).1 ((ec99905_8566_1_29 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8566_1_43 e) (ec99905_8566_1_15 e) (ec99905_8566_1_44 e) (ec99905_8566_1_7 e ec_h0))) (ec99905_8566_1_28 e ec_h0)

private theorem ec99905_8566_1_138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_50 (ec99905_8566_1_136 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

private theorem ec99905_8566_1_140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

private theorem ec99905_8566_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8566_1_50 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

private theorem ec99905_8566_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216008753276) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216008753276) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216008753276) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8566_1_50 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)

private theorem ec99905_8566_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8566_1_139 e)

private theorem ec99905_8566_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)) (ec99905_8566_1_19 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8566_1_50 ec99905_8566_1_45) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_141 e ec99905_8566_1_45 (ec99905_8566_1_19 e) (ec99905_8566_1_134 e) (ec99905_8566_1_138 e)

private theorem ec99905_8566_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_45 (ec99905_8566_1_134 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_45 (ec99905_8566_1_19 e) (ec99905_8566_1_134 e) (ec99905_8566_1_138 e)

private theorem ec99905_8566_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_38 (ec99905_8566_1_133 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_38 (ec99905_8566_1_21 e) (ec99905_8566_1_133 e) (ec99905_8566_1_154 e)

private theorem ec99905_8566_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_36 (ec99905_8566_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_36 (ec99905_8566_1_46 e) (ec99905_8566_1_132 e) (ec99905_8566_1_155 e)

private theorem ec99905_8566_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_33 (ec99905_8566_1_131 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_33 (ec99905_8566_1_47 e) (ec99905_8566_1_131 e) (ec99905_8566_1_156 e)

private theorem ec99905_8566_1_158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_30 (ec99905_8566_1_127 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_30 (ec99905_8566_1_68 e) (ec99905_8566_1_127 e) (ec99905_8566_1_157 e)

private theorem ec99905_8566_1_159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_27 (ec99905_8566_1_126 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_27 (ec99905_8566_1_12 e) (ec99905_8566_1_126 e) (ec99905_8566_1_158 e)

private theorem ec99905_8566_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_26 (ec99905_8566_1_122 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_26 (ec99905_8566_1_48 e) (ec99905_8566_1_122 e) (ec99905_8566_1_159 e)

private theorem ec99905_8566_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_24 (ec99905_8566_1_119 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_24 (ec99905_8566_1_70 e) (ec99905_8566_1_119 e) (ec99905_8566_1_160 e)

private theorem ec99905_8566_1_162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_22 (ec99905_8566_1_110 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_22 (ec99905_8566_1_41 e) (ec99905_8566_1_110 e) (ec99905_8566_1_161 e)

private theorem ec99905_8566_1_163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_17 ec99905_8566_1_94 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_17 (ec99905_8566_1_49 e) ec99905_8566_1_94 (ec99905_8566_1_162 e)

private theorem ec99905_8566_1_164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_11 ec99905_8566_1_73 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_11 ec99905_8566_1_32 ec99905_8566_1_73 (ec99905_8566_1_163 e)

private theorem ec99905_8566_1_165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) ec99905_8566_1_4 ec99905_8566_1_23 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_140 e ec99905_8566_1_4 ec99905_8566_1_37 ec99905_8566_1_23 (ec99905_8566_1_164 e)

private theorem ec99905_8566_1_166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e)) ec99905_8566_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8566_1_50 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_141 e (nat_lit 1) ec99905_8566_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216008753276)) (ec99905_8566_1_165 e)

private theorem ec99905_8566_1_167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8566_1_49 e) (ec99905_8566_1_19 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_69 ec99905_8566_1_90) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_151 e (ec99905_8566_1_49 e) (ec99905_8566_1_19 e) ec99905_8566_1_69 ec99905_8566_1_90 (ec99905_8566_1_142 e ec99905_8566_1_17 (ec99905_8566_1_49 e) ec99905_8566_1_94 (ec99905_8566_1_162 e)) (ec99905_8566_1_153 e)

private theorem ec99905_8566_1_168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_47 e) (ec99905_8566_1_12 e)) (Nat.add ec99905_8566_1_83 ec99905_8566_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_150 e (ec99905_8566_1_47 e) (ec99905_8566_1_12 e) ec99905_8566_1_83 ec99905_8566_1_78 (ec99905_8566_1_141 e ec99905_8566_1_33 (ec99905_8566_1_47 e) (ec99905_8566_1_131 e) (ec99905_8566_1_156 e)) (ec99905_8566_1_141 e ec99905_8566_1_27 (ec99905_8566_1_12 e) (ec99905_8566_1_126 e) (ec99905_8566_1_158 e))

private theorem ec99905_8566_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8566_1_14) (Nat.mul (nat_lit 1048576) ec99905_8566_1_55) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_148 e ec99905_8566_1_14 ec99905_8566_1_55 (nat_lit 1048576) (ec99905_8566_1_166 e)

private theorem ec99905_8566_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8566_1_14)) (Nat.mul (nat_lit 100) ec99905_8566_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_147 e ec99905_8566_1_14 ec99905_8566_1_54 (nat_lit 100) (ec99905_8566_1_142 e (nat_lit 1) ec99905_8566_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216008753276)) (ec99905_8566_1_165 e))

private theorem ec99905_8566_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_69 ec99905_8566_1_90) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_167 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_8566_1_43 e) (ec99905_8566_1_15 e) (ec99905_8566_1_7 e ec_h0) (ec99905_8566_1_44 e))

private theorem ec99905_8566_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8566_1_14 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add (nat_lit 0) ec99905_8566_1_55) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_146 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8566_1_14 (nat_lit 0) ec99905_8566_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8566_1_139 e)) (ec99905_8566_1_166 e)

private theorem ec99905_8566_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add (nat_lit 0) ec99905_8566_1_55) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_172 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_8566_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) ec99905_8566_1_32 ec99905_8566_1_62 → @Eq Real ec99905_8566_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8566_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_59 ec99905_8566_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8566_1_14) ec99905_8566_1_32 ec99905_8566_1_59 ec99905_8566_1_62 (ec99905_8566_1_170 e)

private theorem ec99905_8566_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 7)) ec99905_8566_1_106) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_144 e ec99905_8566_1_106 Bool.false (nat_lit 7) (ec99905_8566_1_171 e ec_h0)

private theorem ec99905_8566_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 52420411391)) ec99905_8566_1_57) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_57 Bool.true (nat_lit 52420411391) (ec99905_8566_1_173 e)

private theorem ec99905_8566_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_117 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_108 ec99905_8566_1_117) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_108 ec99905_8566_1_117 Bool.false Bool.true (ec99905_8566_1_175 e ec_h0)

private theorem ec99905_8566_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_97 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_66 ec99905_8566_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_143 e ec99905_8566_1_66 ec99905_8566_1_97 Bool.true Bool.false (ec99905_8566_1_176 e)

private theorem ec99905_8566_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8566_1_37 (ec99905_8566_1_21 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_61 ec99905_8566_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_151 e ec99905_8566_1_37 (ec99905_8566_1_21 e) ec99905_8566_1_61 ec99905_8566_1_88 (ec99905_8566_1_142 e ec99905_8566_1_4 ec99905_8566_1_37 ec99905_8566_1_23 (ec99905_8566_1_164 e)) (ec99905_8566_1_141 e ec99905_8566_1_38 (ec99905_8566_1_21 e) (ec99905_8566_1_133 e) (ec99905_8566_1_154 e))

private theorem ec99905_8566_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_61 ec99905_8566_1_88) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_179 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_8566_1_35 (ec99905_8566_1_13 e) (ec99905_8566_1_0 e ec_h0).1 ec99905_8566_1_34.1)

private theorem ec99905_8566_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8566_1_70 e) (ec99905_8566_1_68 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_74 ec99905_8566_1_80) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_146 e (ec99905_8566_1_70 e) (ec99905_8566_1_68 e) ec99905_8566_1_74 ec99905_8566_1_80 (ec99905_8566_1_142 e ec99905_8566_1_24 (ec99905_8566_1_70 e) (ec99905_8566_1_119 e) (ec99905_8566_1_160 e)) (ec99905_8566_1_141 e ec99905_8566_1_30 (ec99905_8566_1_68 e) (ec99905_8566_1_127 e) (ec99905_8566_1_157 e))

private theorem ec99905_8566_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_48 e) (ec99905_8566_1_12 e))) (Nat.add ec99905_8566_1_76 ec99905_8566_1_79) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_8566_1_139 e) (ec99905_8566_1_48 e) (ec99905_8566_1_12 e) ec99905_8566_1_76 ec99905_8566_1_79 (ec99905_8566_1_142 e ec99905_8566_1_26 (ec99905_8566_1_48 e) (ec99905_8566_1_122 e) (ec99905_8566_1_159 e)) (ec99905_8566_1_142 e ec99905_8566_1_27 (ec99905_8566_1_12 e) (ec99905_8566_1_126 e) (ec99905_8566_1_158 e))

private theorem ec99905_8566_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 524287999)) ec99905_8566_1_102) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_144 e ec99905_8566_1_102 Bool.false (nat_lit 524287999) (ec99905_8566_1_180 e ec_h0)

private theorem ec99905_8566_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (ec99905_8566_1_70 e) ec99905_8566_1_75 → @Eq Real (ec99905_8566_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_48 e) (ec99905_8566_1_12 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_103 ec99905_8566_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_48 e) (ec99905_8566_1_12 e)) (ec99905_8566_1_70 e) ec99905_8566_1_103 ec99905_8566_1_75 (ec99905_8566_1_182 e)

private theorem ec99905_8566_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8566_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_47 e) (ec99905_8566_1_12 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_81 ec99905_8566_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_149 e (ec99905_8566_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_47 e) (ec99905_8566_1_12 e)) ec99905_8566_1_81 ec99905_8566_1_107 (ec99905_8566_1_142 e ec99905_8566_1_30 (ec99905_8566_1_68 e) (ec99905_8566_1_127 e) (ec99905_8566_1_157 e)) (ec99905_8566_1_168 e)

private theorem ec99905_8566_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8566_1_49 e) (ec99905_8566_1_41 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_71 ec99905_8566_1_67) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_145 e (ec99905_8566_1_41 e) (ec99905_8566_1_49 e) ec99905_8566_1_71 ec99905_8566_1_67 (ec99905_8566_1_142 e ec99905_8566_1_22 (ec99905_8566_1_41 e) (ec99905_8566_1_110 e) (ec99905_8566_1_161 e)) (ec99905_8566_1_141 e ec99905_8566_1_17 (ec99905_8566_1_49 e) ec99905_8566_1_94 (ec99905_8566_1_162 e))

private theorem ec99905_8566_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_71 ec99905_8566_1_67) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_186 e (ec99905_8566_1_42 e).2

private theorem ec99905_8566_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 7)) ec99905_8566_1_100) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_100 Bool.false (nat_lit 7) (ec99905_8566_1_187 e)

private theorem ec99905_8566_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_101 ec99905_8566_1_121) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_143 e ec99905_8566_1_101 ec99905_8566_1_121 Bool.false Bool.false (ec99905_8566_1_188 e)

private theorem ec99905_8566_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8566_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_41 e) ec99905_8566_1_18) (Nat.add ec99905_8566_1_72 ec99905_8566_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_150 e (ec99905_8566_1_41 e) ec99905_8566_1_18 ec99905_8566_1_72 ec99905_8566_1_60 (ec99905_8566_1_141 e ec99905_8566_1_22 (ec99905_8566_1_41 e) (ec99905_8566_1_110 e) (ec99905_8566_1_161 e)) (ec99905_8566_1_169 e)

private theorem ec99905_8566_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8566_1_37 ec99905_8566_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_64 ec99905_8566_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_145 e ec99905_8566_1_32 ec99905_8566_1_37 ec99905_8566_1_64 ec99905_8566_1_58 (ec99905_8566_1_142 e ec99905_8566_1_11 ec99905_8566_1_32 ec99905_8566_1_73 (ec99905_8566_1_163 e)) (ec99905_8566_1_141 e ec99905_8566_1_4 ec99905_8566_1_37 ec99905_8566_1_23 (ec99905_8566_1_164 e))

private theorem ec99905_8566_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_64 ec99905_8566_1_58) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_191 e ec99905_8566_1_34.2

private theorem ec99905_8566_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 524287999)) ec99905_8566_1_95) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_95 Bool.false (nat_lit 524287999) (ec99905_8566_1_192 e)

private theorem ec99905_8566_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8566_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8566_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_59 ec99905_8566_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_174 e (ec99905_8566_1_141 e ec99905_8566_1_11 ec99905_8566_1_32 ec99905_8566_1_73 (ec99905_8566_1_163 e))

private theorem ec99905_8566_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_59 ec99905_8566_1_62) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_194 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8566_1_32 ec99905_8566_1_14 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))

private theorem ec99905_8566_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8566_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_48 e) (ec99905_8566_1_12 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_103 ec99905_8566_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_184 e (ec99905_8566_1_141 e ec99905_8566_1_24 (ec99905_8566_1_70 e) (ec99905_8566_1_119 e) (ec99905_8566_1_160 e))

private theorem ec99905_8566_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 524287999)) ec99905_8566_1_96) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_96 Bool.false (nat_lit 524287999) (ec99905_8566_1_195 e)

private theorem ec99905_8566_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_112 ec99905_8566_1_105) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_112 ec99905_8566_1_105 Bool.false Bool.false (ec99905_8566_1_149 e (ec99905_8566_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_8566_1_19 e)) ec99905_8566_1_82 ec99905_8566_1_93 (ec99905_8566_1_142 e ec99905_8566_1_33 (ec99905_8566_1_47 e) (ec99905_8566_1_131 e) (ec99905_8566_1_156 e)) (ec99905_8566_1_148 e (ec99905_8566_1_19 e) ec99905_8566_1_90 (nat_lit 2) (ec99905_8566_1_153 e)) (ec99905_8566_1_20 e ec99905_8566_1_10 ((by decide +kernel))).2.2.1) (ec99905_8566_1_183 e ec_h0)

private theorem ec99905_8566_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_103 ec99905_8566_1_75) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_196 e ((ec99905_8566_1_56 e).2.2.2.2.2.2.1 (ec99905_8566_1_116 e ec_h0))

private theorem ec99905_8566_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_114 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_98 ec99905_8566_1_114) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_143 e ec99905_8566_1_98 ec99905_8566_1_114 Bool.false Bool.false (ec99905_8566_1_197 e)

private theorem ec99905_8566_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_120 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_118 ec99905_8566_1_120) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_118 ec99905_8566_1_120 Bool.false Bool.false (ec99905_8566_1_199 e ec_h0)

private theorem ec99905_8566_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8566_1_46 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_41 e) ec99905_8566_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_86 ec99905_8566_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_146 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8566_1_46 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8566_1_41 e) ec99905_8566_1_18) ec99905_8566_1_86 ec99905_8566_1_99 (ec99905_8566_1_147 e (ec99905_8566_1_46 e) ec99905_8566_1_85 (nat_lit 65536) (ec99905_8566_1_142 e ec99905_8566_1_36 (ec99905_8566_1_46 e) (ec99905_8566_1_132 e) (ec99905_8566_1_155 e))) (ec99905_8566_1_190 e)

private theorem ec99905_8566_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_86 ec99905_8566_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_202 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_8566_1_41 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_8566_1_13 e) ec99905_8566_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1)

private theorem ec99905_8566_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.mul (Nat.succ (nat_lit 7)) ec99905_8566_1_115) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_144 e ec99905_8566_1_115 Bool.true (nat_lit 7) (ec99905_8566_1_203 e)

private theorem ec99905_8566_1_205 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_98 ec99905_8566_1_114) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_200 e (ec99905_8566_1_144 e ec99905_8566_1_111 Bool.false (nat_lit 524287) (ec99905_8566_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_8566_1_21 e)) (ec99905_8566_1_46 e) ec99905_8566_1_91 ec99905_8566_1_84 (ec99905_8566_1_147 e (ec99905_8566_1_21 e) ec99905_8566_1_87 (nat_lit 1000) (ec99905_8566_1_142 e ec99905_8566_1_38 (ec99905_8566_1_21 e) (ec99905_8566_1_133 e) (ec99905_8566_1_154 e))) (ec99905_8566_1_141 e ec99905_8566_1_36 (ec99905_8566_1_46 e) (ec99905_8566_1_132 e) (ec99905_8566_1_155 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8566_1_13 e) ec99905_8566_1_9 ((by decide +kernel))).2.2.1))

private theorem ec99905_8566_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_109 ec99905_8566_1_124) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_109 ec99905_8566_1_124 Bool.false Bool.false (ec99905_8566_1_145 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8566_1_19 e)) (ec99905_8566_1_48 e) ec99905_8566_1_92 ec99905_8566_1_77 (ec99905_8566_1_147 e (ec99905_8566_1_19 e) ec99905_8566_1_89 (nat_lit 10) (ec99905_8566_1_142 e ec99905_8566_1_45 (ec99905_8566_1_19 e) (ec99905_8566_1_134 e) (ec99905_8566_1_138 e))) (ec99905_8566_1_141 e ec99905_8566_1_26 (ec99905_8566_1_48 e) (ec99905_8566_1_122 e) (ec99905_8566_1_159 e)) (ec99905_8566_1_29 e).2.1) (ec99905_8566_1_198 e ec_h0)

private theorem ec99905_8566_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_66 ec99905_8566_1_97) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_178 e (ec99905_8566_1_193 e)

private theorem ec99905_8566_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_137 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_130 ec99905_8566_1_137) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_130 ec99905_8566_1_137 Bool.false Bool.true (ec99905_8566_1_206 e ec_h0)

private theorem ec99905_8566_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_108 ec99905_8566_1_117) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_177 e ec_h0 (ec99905_8566_1_204 e)

private theorem ec99905_8566_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) ec99905_8566_1_129 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_125 ec99905_8566_1_129) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8566_1_143 e ec99905_8566_1_125 ec99905_8566_1_129 Bool.true Bool.false (ec99905_8566_1_209 e ec_h0)

private theorem ec99905_8566_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8566_1_139 e) (Nat.add ec99905_8566_1_101 ec99905_8566_1_121) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8566_1_189 e (ec99905_8566_1_205 e)

private theorem ec99905_8566_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e)) → @LT.lt Real Real.instLT (ec99905_8566_1_65 e) (ec99905_8566_1_63 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_8566_1_63 e) (ec99905_8566_1_65 e) h

private theorem ec99905_8566_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 216008753276) ec99905_8566_1_50 (ec99905_8566_1_136 e) (Nat.add ec99905_8566_1_135 ec99905_8566_1_152) (ec99905_8566_1_143 e ec99905_8566_1_135 ec99905_8566_1_152 Bool.true Bool.true (ec99905_8566_1_143 e ec99905_8566_1_123 ec99905_8566_1_128 Bool.true Bool.false (ec99905_8566_1_143 e ec99905_8566_1_104 ec99905_8566_1_113 Bool.true Bool.true (ec99905_8566_1_181 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_8566_1_65 e) (ec99905_8566_1_63 e) (ec99905_8566_1_212 e h) (ec99905_8566_1_116 e ec_h0))) (ec99905_8566_1_207 e)) (ec99905_8566_1_211 e)) (ec99905_8566_1_208 e ec_h0 (ec99905_8566_1_210 e ec_h0 (ec99905_8566_1_201 e ec_h0 (ec99905_8566_1_185 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_8566_1_40 e) (ec99905_8566_1_1 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8566_1_65 e) (ec99905_8566_1_63 e) ((ec99905_8566_1_56 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_8566_1_15 e) ec99905_8566_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8566_1_1 e) (ec99905_8566_1_28 e ec_h0))) (ec99905_8566_1_212 e h)))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma bits_le_quota : e.bits ≤ e.quota :=
  e.bit_size_s841.trans (by 
                         exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8566_1_63 e) (ec99905_8566_1_65 e)) (ec99905_8566_1_213 e ec_h0))))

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

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec23643_5585_1_4 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec23643_5585_1_91 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec23643_5585_1_86 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec23643_5585_1_86 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec23643_5585_1_86

private theorem ec23643_5585_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec23643_5585_1_31 (ec23643_5585_1_35 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec23643_5585_1_31) (@Nat.cast Real Real.instNatCast (ec23643_5585_1_35 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec23643_5585_1_31 (ec23643_5585_1_35 e)

private theorem ec23643_5585_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5585_1_48 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5585_1_48 e) ec23643_5585_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5585_1_48 e) ec23643_5585_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_5585_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_48 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_5585_1_48 e) → @LE.le Real Real.instLE (ec23643_5585_1_48 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5585_1_48 e) ec23643_5585_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec23643_5585_1_48 e) ec23643_5585_1_36 ((by decide +kernel))).2

private theorem ec23643_5585_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_5585_1_48 e) ec23643_5585_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_5585_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_48 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_5585_1_186 e).2.1

private theorem ec23643_5585_1_201 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_5585_1_197)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_5585_1_197)) ec23643_5585_1_197) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec23643_5585_1_197

private theorem ec23643_5585_1_202 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_5585_1_197) :=
  ec23643_5585_1_201.1

private theorem ec23643_5585_1_203 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_5585_1_197)) ec23643_5585_1_197 :=
  ec23643_5585_1_201.2

private theorem ec23643_5585_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec23643_5585_1_190 e) ec23643_5585_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec23643_5585_1_190 e)) (@Nat.cast Real Real.instNatCast ec23643_5585_1_34)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec23643_5585_1_190 e) ec23643_5585_1_34

private theorem ec23643_5585_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec23643_5585_1_90 (ec23643_5585_1_79 e)) (ec23643_5585_1_79 e) Bool.false (nat_lit 6) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec23643_5585_1_90 (ec23643_5585_1_79 e) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec23643_5585_1_31)

private theorem ec23643_5585_1_248 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23643_5585_1_197) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec23643_5585_1_50)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec23643_5585_1_197 ec23643_5585_1_50 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec23643_5585_1_286 :
    @LE.le Real Real.instLE ec23643_5585_1_68 ec23643_5585_1_78 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec23643_5585_1_68 ec23643_5585_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec23643_5585_1_68 ec23643_5585_1_50 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec23643_5585_1_34))

private theorem ec23643_5585_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240254916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240254916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240254916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e)

private theorem ec23643_5585_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240254916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240254916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240254916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e)

private theorem ec23643_5585_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e) ec23643_5585_1_28 (ec23643_5585_1_268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e)

private theorem ec23643_5585_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_289 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_289 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_289 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_289 e)

private theorem ec23643_5585_1_298 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275 ec23643_5585_1_26 ec23643_5585_1_275 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275

private theorem ec23643_5585_1_299 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275

private theorem ec23643_5585_1_300 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275

private theorem ec23643_5585_1_302 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_5585_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_5585_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_5585_1_297

private theorem ec23643_5585_1_304 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_5585_1_297 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_5585_1_297 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_5585_1_297

private theorem ec23643_5585_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_24 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e)

private theorem ec23643_5585_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e) ec23643_5585_1_24 (ec23643_5585_1_283 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e)

private theorem ec23643_5585_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_24 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e)

private theorem ec23643_5585_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_5585_1_200) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_48 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec23643_5585_1_200 (ec23643_5585_1_48 e) (ec23643_5585_1_4 e ec_h0) ec23643_5585_1_202

private theorem ec23643_5585_1_330 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312

private theorem ec23643_5585_1_331 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312 ec23643_5585_1_57 ec23643_5585_1_312 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312

private theorem ec23643_5585_1_332 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312

private theorem ec23643_5585_1_336 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312

private theorem ec23643_5585_1_337 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_5585_1_334 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_5585_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_5585_1_334

private theorem ec23643_5585_1_338 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_5585_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_5585_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_5585_1_334

private theorem ec23643_5585_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240254936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240254936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240254936) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e)

private theorem ec23643_5585_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240254936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240254936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240254936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_52 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e)

private theorem ec23643_5585_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240254936) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240254936) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240254936) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_52 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e)

private theorem ec23643_5585_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e) ec23643_5585_1_52 (ec23643_5585_1_322 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e)

private theorem ec23643_5585_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_340 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_340 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_340 e)

private theorem ec23643_5585_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_340 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_340 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_5585_1_340 e)

private theorem ec23643_5585_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_340 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_340 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_340 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_340 e)

private theorem ec23643_5585_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_340 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_340 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_340 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_340 e)

private theorem ec23643_5585_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e)

private theorem ec23643_5585_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e)

private theorem ec23643_5585_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5585_1_250 e) ec23643_5585_1_231) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_5585_1_250 e) ec23643_5585_1_231 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec23643_5585_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e)

private theorem ec23643_5585_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e) ec23643_5585_1_53 (ec23643_5585_1_329 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e)

private theorem ec23643_5585_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_351 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_351 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_351 e)

private theorem ec23643_5585_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e) ec23643_5585_1_65 (ec23643_5585_1_369 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e)

private theorem ec23643_5585_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_65 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e)

private theorem ec23643_5585_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e)

private theorem ec23643_5585_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_65 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e)

private theorem ec23643_5585_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e) ec23643_5585_1_66 (ec23643_5585_1_387 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e)

private theorem ec23643_5585_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 525074472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 525074472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 525074472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_66 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e)

private theorem ec23643_5585_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 525074472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 525074472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 525074472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e)

private theorem ec23643_5585_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 525074472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 525074472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 525074472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_66 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e)

private theorem ec23643_5585_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_396 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_396 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_5585_1_396 e)

private theorem ec23643_5585_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_396 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_396 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_396 e)

private theorem ec23643_5585_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_396 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_396 e)

private theorem ec23643_5585_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_396 e)

private theorem ec23643_5585_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240255036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240255036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240255036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_111 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e)

private theorem ec23643_5585_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240255036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240255036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240255036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e)

private theorem ec23643_5585_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) ec23643_5585_1_111 (ec23643_5585_1_389 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e)

private theorem ec23643_5585_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240255036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240255036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240255036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_111 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e)

private theorem ec23643_5585_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_407 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_407 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_407 e)

private theorem ec23643_5585_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_407 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_407 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_407 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_407 e)

private theorem ec23643_5585_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_407 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_407 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_407 e)

private theorem ec23643_5585_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_407 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_407 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_5585_1_407 e)

private theorem ec23643_5585_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_396 e) ec23643_5585_1_50 ec23643_5585_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_396 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_5585_1_50) (Nat.mul n ec23643_5585_1_102) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_400 e ec23643_5585_1_50 ec23643_5585_1_102

private theorem ec23643_5585_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_29 (ec23643_5585_1_416 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e) ec23643_5585_1_10 ec23643_5585_1_153 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e) ec23643_5585_1_10 (ec23643_5585_1_199 e) ec23643_5585_1_153 (ec23643_5585_1_293 e)

private theorem ec23643_5585_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_407 e) ec23643_5585_1_50 ec23643_5585_1_149 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_407 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_5585_1_50) (Nat.mul n ec23643_5585_1_149) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_413 e ec23643_5585_1_50 ec23643_5585_1_149

private theorem ec23643_5585_1_425 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275 ec23643_5585_1_17 ec23643_5585_1_131 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275 ec23643_5585_1_17 ec23643_5585_1_204 ec23643_5585_1_131 ec23643_5585_1_298

private theorem ec23643_5585_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e) ec23643_5585_1_16 (ec23643_5585_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e) ec23643_5585_1_16 (ec23643_5585_1_79 e) (ec23643_5585_1_237 e) (ec23643_5585_1_313 e)

private theorem ec23643_5585_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8120) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e)

private theorem ec23643_5585_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e)

private theorem ec23643_5585_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8120) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8120) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8120) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e)

private theorem ec23643_5585_1_439 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) ec23643_5585_1_109 (ec23643_5585_1_431 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e)

private theorem ec23643_5585_1_441 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_440 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_440 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_440 e)

private theorem ec23643_5585_1_442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_440 e)

private theorem ec23643_5585_1_443 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_440 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_440 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_5585_1_440 e)

private theorem ec23643_5585_1_444 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_440 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_440 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_440 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_440 e)

private theorem ec23643_5585_1_446 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312 ec23643_5585_1_25 ec23643_5585_1_273 :=
  ec23643_5585_1_330 ec23643_5585_1_25 ec23643_5585_1_20 ec23643_5585_1_273 ec23643_5585_1_331

private theorem ec23643_5585_1_448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e) ec23643_5585_1_39 (ec23643_5585_1_270 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_341 e ec23643_5585_1_39 ec23643_5585_1_68 (ec23643_5585_1_270 e) (ec23643_5585_1_344 e)

private theorem ec23643_5585_1_450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_440 e) ec23643_5585_1_50 ec23643_5585_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_440 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_5585_1_50) (Nat.mul n ec23643_5585_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_440 e) ec23643_5585_1_50 ec23643_5585_1_139

private theorem ec23643_5585_1_455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e) ec23643_5585_1_27 (ec23643_5585_1_284 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_352 e ec23643_5585_1_27 (ec23643_5585_1_72 e) (ec23643_5585_1_284 e) (ec23643_5585_1_355 e)

private theorem ec23643_5585_1_458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e) ec23643_5585_1_33 (ec23643_5585_1_349 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_382 e ec23643_5585_1_33 ec23643_5585_1_68 (ec23643_5585_1_349 e) (ec23643_5585_1_378 e)

private theorem ec23643_5585_1_459 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312 ec23643_5585_1_1 ec23643_5585_1_145 :=
  ec23643_5585_1_330 ec23643_5585_1_1 ec23643_5585_1_204 ec23643_5585_1_145 ec23643_5585_1_446

private theorem ec23643_5585_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e) ec23643_5585_1_2 ec23643_5585_1_147 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_341 e ec23643_5585_1_2 (ec23643_5585_1_199 e) ec23643_5585_1_147 (ec23643_5585_1_448 e)

private theorem ec23643_5585_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e) ec23643_5585_1_37 (ec23643_5585_1_319 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_395 e ec23643_5585_1_37 (ec23643_5585_1_250 e) (ec23643_5585_1_319 e) (ec23643_5585_1_393 e)

private theorem ec23643_5585_1_464 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e) ec23643_5585_1_5 ec23643_5585_1_132 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_352 e ec23643_5585_1_5 (ec23643_5585_1_220 e) ec23643_5585_1_132 (ec23643_5585_1_455 e)

private theorem ec23643_5585_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) ec23643_5585_1_59 (ec23643_5585_1_366 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_406 e ec23643_5585_1_59 ec23643_5585_1_68 (ec23643_5585_1_366 e) (ec23643_5585_1_408 e)

private theorem ec23643_5585_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e)) ec23643_5585_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_52 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_342 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240254936)) (ec23643_5585_1_461 e)

private theorem ec23643_5585_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_0 (ec23643_5585_1_363 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e)

private theorem ec23643_5585_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e) ec23643_5585_1_13 (ec23643_5585_1_276 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_382 e ec23643_5585_1_13 (ec23643_5585_1_199 e) (ec23643_5585_1_276 e) (ec23643_5585_1_458 e)

private theorem ec23643_5585_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e)) (ec23643_5585_1_199 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_65 ec23643_5585_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_383 e ec23643_5585_1_13 (ec23643_5585_1_199 e) (ec23643_5585_1_276 e) (ec23643_5585_1_458 e)

private theorem ec23643_5585_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e) ec23643_5585_1_11 ec23643_5585_1_122 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_395 e ec23643_5585_1_11 (ec23643_5585_1_259 e) ec23643_5585_1_122 (ec23643_5585_1_463 e)

private theorem ec23643_5585_1_477 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) ec23643_5585_1_60 (ec23643_5585_1_426 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_434 e ec23643_5585_1_60 ec23643_5585_1_20 (ec23643_5585_1_426 e) (ec23643_5585_1_439 e)

private theorem ec23643_5585_1_480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) ec23643_5585_1_30 (ec23643_5585_1_310 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_406 e ec23643_5585_1_30 (ec23643_5585_1_199 e) (ec23643_5585_1_310 e) (ec23643_5585_1_466 e)

private theorem ec23643_5585_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_483 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_239 (ec23643_5585_1_481 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6071600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6071600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_239 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)

private theorem ec23643_5585_1_488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_489 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_490 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_485 e)

private theorem ec23643_5585_1_497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e)) ec23643_5585_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_66 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_394 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 525074472)) (ec23643_5585_1_475 e)

private theorem ec23643_5585_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) ec23643_5585_1_204 ec23643_5585_1_254 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_5585_1_204) (Nat.mul n ec23643_5585_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_488 e ec23643_5585_1_204 ec23643_5585_1_254

private theorem ec23643_5585_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) ec23643_5585_1_8 ec23643_5585_1_138 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_406 e ec23643_5585_1_8 (ec23643_5585_1_250 e) ec23643_5585_1_138 (ec23643_5585_1_480 e)

private theorem ec23643_5585_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) ec23643_5585_1_38 (ec23643_5585_1_379 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_434 e ec23643_5585_1_38 (ec23643_5585_1_259 e) (ec23643_5585_1_379 e) (ec23643_5585_1_477 e)

private theorem ec23643_5585_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e)) ec23643_5585_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_111 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_409 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240255036)) (ec23643_5585_1_500 e)

private theorem ec23643_5585_1_503 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) ec23643_5585_1_12 ec23643_5585_1_129 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_434 e ec23643_5585_1_12 (ec23643_5585_1_360 e) ec23643_5585_1_129 (ec23643_5585_1_501 e)

private theorem ec23643_5585_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e)) ec23643_5585_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_109 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_436 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8120)) (ec23643_5585_1_503 e)

private theorem ec23643_5585_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_233 (ec23643_5585_1_479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_233 ec23643_5585_1_22 (ec23643_5585_1_479 e) (ec23643_5585_1_484 e)

private theorem ec23643_5585_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_223 (ec23643_5585_1_476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_223 ec23643_5585_1_23 (ec23643_5585_1_476 e) (ec23643_5585_1_506 e)

private theorem ec23643_5585_1_508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_215 (ec23643_5585_1_474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_215 ec23643_5585_1_20 (ec23643_5585_1_474 e) (ec23643_5585_1_507 e)

private theorem ec23643_5585_1_509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) ec23643_5585_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 ec23643_5585_1_215) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_482 e ec23643_5585_1_215 ec23643_5585_1_20 (ec23643_5585_1_474 e) (ec23643_5585_1_507 e)

private theorem ec23643_5585_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_206 (ec23643_5585_1_471 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_206 (ec23643_5585_1_228 e) (ec23643_5585_1_471 e) (ec23643_5585_1_508 e)

private theorem ec23643_5585_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_195 (ec23643_5585_1_467 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_195 (ec23643_5585_1_208 e) (ec23643_5585_1_467 e) (ec23643_5585_1_510 e)

private theorem ec23643_5585_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_187 (ec23643_5585_1_462 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_187 (ec23643_5585_1_259 e) (ec23643_5585_1_462 e) (ec23643_5585_1_511 e)

private theorem ec23643_5585_1_513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_182 (ec23643_5585_1_452 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_182 (ec23643_5585_1_360 e) (ec23643_5585_1_452 e) (ec23643_5585_1_512 e)

private theorem ec23643_5585_1_514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_172 (ec23643_5585_1_437 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_172 (ec23643_5585_1_118 e) (ec23643_5585_1_437 e) (ec23643_5585_1_513 e)

private theorem ec23643_5585_1_515 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_135 (ec23643_5585_1_427 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_135 (ec23643_5585_1_72 e) (ec23643_5585_1_427 e) (ec23643_5585_1_514 e)

private theorem ec23643_5585_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) (ec23643_5585_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 ec23643_5585_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_482 e ec23643_5585_1_135 (ec23643_5585_1_72 e) (ec23643_5585_1_427 e) (ec23643_5585_1_514 e)

private theorem ec23643_5585_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_104 ec23643_5585_1_390 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_104 (ec23643_5585_1_220 e) ec23643_5585_1_390 (ec23643_5585_1_515 e)

private theorem ec23643_5585_1_518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_67 ec23643_5585_1_357 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_67 ec23643_5585_1_197 ec23643_5585_1_357 (ec23643_5585_1_517 e)

private theorem ec23643_5585_1_519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) ec23643_5585_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 ec23643_5585_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_482 e ec23643_5585_1_32 ec23643_5585_1_209 ec23643_5585_1_272 (ec23643_5585_1_518 e)

private theorem ec23643_5585_1_520 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_5585_1_209) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_239 ec23643_5585_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_487 e ec23643_5585_1_32 ec23643_5585_1_209 ec23643_5585_1_272 (ec23643_5585_1_518 e)

private theorem ec23643_5585_1_521 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_32 ec23643_5585_1_272 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_32 ec23643_5585_1_209 ec23643_5585_1_272 (ec23643_5585_1_518 e)

private theorem ec23643_5585_1_522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) ec23643_5585_1_209 ec23643_5585_1_262 → @Eq Real ec23643_5585_1_209 ec23643_5585_1_197 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_274 ec23643_5585_1_262) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_491 e ec23643_5585_1_197 ec23643_5585_1_209 ec23643_5585_1_274 ec23643_5585_1_262 (ec23643_5585_1_487 e ec23643_5585_1_67 ec23643_5585_1_197 ec23643_5585_1_357 (ec23643_5585_1_517 e))

private theorem ec23643_5585_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec23643_5585_1_449) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_449 Bool.false (nat_lit 12799) (ec23643_5585_1_489 e ec23643_5585_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_5585_1_47 ec23643_5585_1_22) ec23643_5585_1_328 ec23643_5585_1_417 (ec23643_5585_1_487 e ec23643_5585_1_223 ec23643_5585_1_23 (ec23643_5585_1_476 e) (ec23643_5585_1_506 e)) (ec23643_5585_1_495 e ec23643_5585_1_47 ec23643_5585_1_22 ec23643_5585_1_326 ec23643_5585_1_333 (ec23643_5585_1_488 e ec23643_5585_1_20 ec23643_5585_1_324 (nat_lit 1) (ec23643_5585_1_509 e)) (ec23643_5585_1_482 e ec23643_5585_1_233 ec23643_5585_1_22 (ec23643_5585_1_479 e) (ec23643_5585_1_484 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))))

private theorem ec23643_5585_1_524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5585_1_259 e) ec23643_5585_1_20) (Nat.add ec23643_5585_1_308 ec23643_5585_1_324) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_495 e (ec23643_5585_1_259 e) ec23643_5585_1_20 ec23643_5585_1_308 ec23643_5585_1_324 (ec23643_5585_1_482 e ec23643_5585_1_187 (ec23643_5585_1_259 e) (ec23643_5585_1_462 e) (ec23643_5585_1_511 e)) (ec23643_5585_1_509 e)

private theorem ec23643_5585_1_525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_5585_1_208 e) (ec23643_5585_1_228 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_316 ec23643_5585_1_321) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_489 e (ec23643_5585_1_208 e) (ec23643_5585_1_228 e) ec23643_5585_1_316 ec23643_5585_1_321 (ec23643_5585_1_487 e ec23643_5585_1_195 (ec23643_5585_1_208 e) (ec23643_5585_1_467 e) (ec23643_5585_1_510 e)) (ec23643_5585_1_482 e ec23643_5585_1_206 (ec23643_5585_1_228 e) (ec23643_5585_1_471 e) (ec23643_5585_1_508 e))

private theorem ec23643_5585_1_526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_316 ec23643_5585_1_321) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_525 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec23643_5585_1_199 e) (ec23643_5585_1_213 e) (ec23643_5585_1_143 e))

private theorem ec23643_5585_1_527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_5585_1_204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_239 ec23643_5585_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_487 e ec23643_5585_1_19 ec23643_5585_1_204 ec23643_5585_1_127 (ec23643_5585_1_521 e)

private theorem ec23643_5585_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) ec23643_5585_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 ec23643_5585_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_482 e ec23643_5585_1_19 ec23643_5585_1_204 ec23643_5585_1_127 (ec23643_5585_1_521 e)

private theorem ec23643_5585_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) ec23643_5585_1_19 ec23643_5585_1_127 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_483 e ec23643_5585_1_19 ec23643_5585_1_204 ec23643_5585_1_127 (ec23643_5585_1_521 e)

private theorem ec23643_5585_1_530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (ec23643_5585_1_72 e) ec23643_5585_1_285 → @LE.le Real Real.instLE ec23643_5585_1_209 (ec23643_5585_1_72 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_267 ec23643_5585_1_285) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_490 e ec23643_5585_1_209 (ec23643_5585_1_72 e) ec23643_5585_1_267 ec23643_5585_1_285 (ec23643_5585_1_520 e)

private theorem ec23643_5585_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5585_1_118 e) ec23643_5585_1_23) (Nat.add ec23643_5585_1_295 ec23643_5585_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_495 e (ec23643_5585_1_118 e) ec23643_5585_1_23 ec23643_5585_1_295 ec23643_5585_1_327 (ec23643_5585_1_482 e ec23643_5585_1_172 (ec23643_5585_1_118 e) (ec23643_5585_1_437 e) (ec23643_5585_1_513 e)) (ec23643_5585_1_482 e ec23643_5585_1_223 ec23643_5585_1_23 (ec23643_5585_1_476 e) (ec23643_5585_1_506 e))

private theorem ec23643_5585_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec23643_5585_1_403) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_403 Bool.false (nat_lit 12799) (ec23643_5585_1_526 e)

private theorem ec23643_5585_1_533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_5585_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_239 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_487 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6071600)) (ec23643_5585_1_529 e)

private theorem ec23643_5585_1_534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e)) ec23643_5585_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_482 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6071600)) (ec23643_5585_1_529 e)

private theorem ec23643_5585_1_535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23643_5585_1_204) (Nat.mul (nat_lit 1) ec23643_5585_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_499 e (nat_lit 1) (ec23643_5585_1_528 e)

private theorem ec23643_5585_1_536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_5585_1_204)) (Nat.mul (nat_lit 100) ec23643_5585_1_257) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_492 e ec23643_5585_1_204 ec23643_5585_1_257 (nat_lit 100) (ec23643_5585_1_527 e)

private theorem ec23643_5585_1_537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) (Nat.mul (nat_lit 406) ec23643_5585_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_499 e (nat_lit 406) (ec23643_5585_1_528 e)

private theorem ec23643_5585_1_538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_5585_1_50) (Nat.mul (nat_lit 70) ec23643_5585_1_247) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_488 e ec23643_5585_1_50 ec23643_5585_1_247 (nat_lit 70) (ec23643_5585_1_534 e)

private theorem ec23643_5585_1_539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_5585_1_50)) (Nat.mul (nat_lit 100) ec23643_5585_1_249) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_492 e ec23643_5585_1_50 ec23643_5585_1_249 (nat_lit 100) (ec23643_5585_1_533 e)

private theorem ec23643_5585_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) ec23643_5585_1_83 ec23643_5585_1_256 → @LT.lt Real Real.instLT ec23643_5585_1_212 ec23643_5585_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_263 ec23643_5585_1_256) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_496 e ec23643_5585_1_212 ec23643_5585_1_83 ec23643_5585_1_263 ec23643_5585_1_256 (ec23643_5585_1_536 e)

private theorem ec23643_5585_1_541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_5585_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add (nat_lit 0) ec23643_5585_1_247) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_496 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_5585_1_50 (nat_lit 0) ec23643_5585_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_5585_1_485 e)) (ec23643_5585_1_534 e)

private theorem ec23643_5585_1_542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add (nat_lit 0) ec23643_5585_1_247) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_541 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec23643_5585_1_543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) ec23643_5585_1_197 ec23643_5585_1_277 → @Eq Real ec23643_5585_1_197 ec23643_5585_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_251 ec23643_5585_1_277) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_491 e ec23643_5585_1_86 ec23643_5585_1_197 ec23643_5585_1_251 ec23643_5585_1_277 (ec23643_5585_1_539 e)

private theorem ec23643_5585_1_544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 1238909)) ec23643_5585_1_253) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_253 Bool.true (nat_lit 1238909) (ec23643_5585_1_542 e)

private theorem ec23643_5585_1_545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) ec23643_5585_1_362 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_269 ec23643_5585_1_362) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_493 e ec23643_5585_1_269 ec23643_5585_1_362 Bool.true Bool.true (ec23643_5585_1_544 e)

private theorem ec23643_5585_1_546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_5585_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_339 ec23643_5585_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_490 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23643_5585_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec23643_5585_1_204) ec23643_5585_1_339 ec23643_5585_1_264 (ec23643_5585_1_492 e ec23643_5585_1_22 ec23643_5585_1_335 (nat_lit 256) (ec23643_5585_1_487 e ec23643_5585_1_233 ec23643_5585_1_22 (ec23643_5585_1_479 e) (ec23643_5585_1_484 e))) (ec23643_5585_1_537 e)

private theorem ec23643_5585_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_339 ec23643_5585_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_546 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec23643_5585_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 49)) ec23643_5585_1_391) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_391 Bool.false (nat_lit 49) (ec23643_5585_1_547 e)

private theorem ec23643_5585_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_5585_1_20 ec23643_5585_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_325 ec23643_5585_1_254) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_489 e ec23643_5585_1_20 ec23643_5585_1_204 ec23643_5585_1_325 ec23643_5585_1_254 (ec23643_5585_1_487 e ec23643_5585_1_215 ec23643_5585_1_20 (ec23643_5585_1_474 e) (ec23643_5585_1_507 e)) (ec23643_5585_1_528 e)

private theorem ec23643_5585_1_550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_325 ec23643_5585_1_254) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_549 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec23643_5585_1_551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) ec23643_5585_1_370 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_392 ec23643_5585_1_370) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_493 e ec23643_5585_1_392 ec23643_5585_1_370 Bool.false Bool.false (ec23643_5585_1_548 e)

private theorem ec23643_5585_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec23643_5585_1_384) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_384 Bool.false (nat_lit 25599) (ec23643_5585_1_550 e)

private theorem ec23643_5585_1_553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_5585_1_228 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5585_1_118 e) ec23643_5585_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_320 ec23643_5585_1_402) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_489 e (ec23643_5585_1_228 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5585_1_118 e) ec23643_5585_1_23) ec23643_5585_1_320 ec23643_5585_1_402 (ec23643_5585_1_487 e ec23643_5585_1_206 (ec23643_5585_1_228 e) (ec23643_5585_1_471 e) (ec23643_5585_1_508 e)) (ec23643_5585_1_531 e)

private theorem ec23643_5585_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) ec23643_5585_1_451 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_388 ec23643_5585_1_451) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_493 e ec23643_5585_1_388 ec23643_5585_1_451 Bool.false Bool.false (ec23643_5585_1_552 e)

private theorem ec23643_5585_1_555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec23643_5585_1_118 e) (ec23643_5585_1_72 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_291 ec23643_5585_1_285) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_490 e (ec23643_5585_1_118 e) (ec23643_5585_1_72 e) ec23643_5585_1_291 ec23643_5585_1_285 (ec23643_5585_1_487 e ec23643_5585_1_172 (ec23643_5585_1_118 e) (ec23643_5585_1_437 e) (ec23643_5585_1_513 e)) (ec23643_5585_1_516 e)

private theorem ec23643_5585_1_556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec23643_5585_1_220 e) (ec23643_5585_1_360 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_281 ec23643_5585_1_301) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_496 e (ec23643_5585_1_220 e) (ec23643_5585_1_360 e) ec23643_5585_1_281 ec23643_5585_1_301 (ec23643_5585_1_487 e ec23643_5585_1_104 (ec23643_5585_1_220 e) ec23643_5585_1_390 (ec23643_5585_1_515 e)) (ec23643_5585_1_482 e ec23643_5585_1_182 (ec23643_5585_1_360 e) (ec23643_5585_1_452 e) (ec23643_5585_1_512 e))

private theorem ec23643_5585_1_557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_5585_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5585_1_208 e) ec23643_5585_1_210) (Nat.add ec23643_5585_1_315 ec23643_5585_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_495 e (ec23643_5585_1_208 e) ec23643_5585_1_210 ec23643_5585_1_315 ec23643_5585_1_266 (ec23643_5585_1_482 e ec23643_5585_1_195 (ec23643_5585_1_208 e) (ec23643_5585_1_467 e) (ec23643_5585_1_510 e)) (ec23643_5585_1_535 e)

private theorem ec23643_5585_1_558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_5585_1_360 e) (ec23643_5585_1_280 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_303 ec23643_5585_1_404) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_489 e (ec23643_5585_1_360 e) (ec23643_5585_1_280 e) ec23643_5585_1_303 ec23643_5585_1_404 (ec23643_5585_1_487 e ec23643_5585_1_182 (ec23643_5585_1_360 e) (ec23643_5585_1_452 e) (ec23643_5585_1_512 e)) (ec23643_5585_1_524 e)

private theorem ec23643_5585_1_559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_5585_1_220 e) (ec23643_5585_1_114 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_294 ec23643_5585_1_278) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_491 e (ec23643_5585_1_114 e) (ec23643_5585_1_220 e) ec23643_5585_1_294 ec23643_5585_1_278 (ec23643_5585_1_492 e (ec23643_5585_1_72 e) ec23643_5585_1_287 (nat_lit 2) (ec23643_5585_1_487 e ec23643_5585_1_135 (ec23643_5585_1_72 e) (ec23643_5585_1_427 e) (ec23643_5585_1_514 e))) (ec23643_5585_1_482 e ec23643_5585_1_104 (ec23643_5585_1_220 e) ec23643_5585_1_390 (ec23643_5585_1_515 e))

private theorem ec23643_5585_1_560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_294 ec23643_5585_1_278) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_559 e (ec23643_5585_1_193 e)

private theorem ec23643_5585_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec23643_5585_1_209 (ec23643_5585_1_72 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_267 ec23643_5585_1_285) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_530 e (ec23643_5585_1_516 e)

private theorem ec23643_5585_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec23643_5585_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_373 Bool.false (nat_lit 12799) (ec23643_5585_1_560 e)

private theorem ec23643_5585_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_267 ec23643_5585_1_285) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_5585_1_561 e (ec23643_5585_1_323 e ec_h0)

private theorem ec23643_5585_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec23643_5585_1_368) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_5585_1_494 e ec23643_5585_1_368 Bool.false (nat_lit 12799) (ec23643_5585_1_563 e ec_h0)

private theorem ec23643_5585_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_5585_1_209 ec23643_5585_1_197 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_274 ec23643_5585_1_262) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_522 e (ec23643_5585_1_519 e)

private theorem ec23643_5585_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_274 ec23643_5585_1_262) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_565 e ec23643_5585_1_203

private theorem ec23643_5585_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec23643_5585_1_364) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_364 Bool.false (nat_lit 12799) (ec23643_5585_1_566 e)

private theorem ec23643_5585_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) ec23643_5585_1_377 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_367 ec23643_5585_1_377) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_493 e ec23643_5585_1_367 ec23643_5585_1_377 Bool.false Bool.false (ec23643_5585_1_567 e)

private theorem ec23643_5585_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_5585_1_197 ec23643_5585_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_251 ec23643_5585_1_277) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_543 e (ec23643_5585_1_482 e ec23643_5585_1_67 ec23643_5585_1_197 ec23643_5585_1_357 (ec23643_5585_1_517 e))

private theorem ec23643_5585_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_251 ec23643_5585_1_277) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_569 e ec23643_5585_1_248

private theorem ec23643_5585_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec23643_5585_1_361) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_361 Bool.false (nat_lit 12799) (ec23643_5585_1_570 e)

private theorem ec23643_5585_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) ec23643_5585_1_410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_365 ec23643_5585_1_410) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_493 e ec23643_5585_1_365 ec23643_5585_1_410 Bool.false Bool.false (ec23643_5585_1_571 e)

private theorem ec23643_5585_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_5585_1_212 ec23643_5585_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_263 ec23643_5585_1_256) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_540 e (ec23643_5585_1_538 e)

private theorem ec23643_5585_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_263 ec23643_5585_1_256) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_573 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec23643_5585_1_575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec23643_5585_1_259 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5585_1_208 e) ec23643_5585_1_210) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_306 ec23643_5585_1_375) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_490 e (ec23643_5585_1_259 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5585_1_208 e) ec23643_5585_1_210) ec23643_5585_1_306 ec23643_5585_1_375 (ec23643_5585_1_487 e ec23643_5585_1_187 (ec23643_5585_1_259 e) (ec23643_5585_1_462 e) (ec23643_5585_1_511 e)) (ec23643_5585_1_557 e)

private theorem ec23643_5585_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.mul (Nat.succ (nat_lit 586)) ec23643_5585_1_359) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_494 e ec23643_5585_1_359 Bool.true (nat_lit 586) (ec23643_5585_1_574 e)

private theorem ec23643_5585_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_388 ec23643_5585_1_451) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_554 e (ec23643_5585_1_523 e)

private theorem ec23643_5585_1_578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) ec23643_5585_1_454 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_460 ec23643_5585_1_454) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_493 e ec23643_5585_1_460 ec23643_5585_1_454 Bool.false Bool.false (ec23643_5585_1_577 e)

private theorem ec23643_5585_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_365 ec23643_5585_1_410) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_572 e (ec23643_5585_1_532 e)

private theorem ec23643_5585_1_580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_392 ec23643_5585_1_370) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_5585_1_551 e (ec23643_5585_1_564 e ec_h0)

private theorem ec23643_5585_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_269 ec23643_5585_1_362) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_545 e (ec23643_5585_1_576 e)

private theorem ec23643_5585_1_582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_367 ec23643_5585_1_377) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_568 e (ec23643_5585_1_562 e)

private theorem ec23643_5585_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) ec23643_5585_1_453 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_447 ec23643_5585_1_453) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_493 e ec23643_5585_1_447 ec23643_5585_1_453 Bool.false Bool.false (ec23643_5585_1_582 e)

private theorem ec23643_5585_1_584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_460 ec23643_5585_1_454) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_5585_1_578 e (ec23643_5585_1_580 e ec_h0)

private theorem ec23643_5585_1_585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) ec23643_5585_1_486 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_478 ec23643_5585_1_486) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_5585_1_493 e ec23643_5585_1_478 ec23643_5585_1_486 Bool.false Bool.true (ec23643_5585_1_584 e ec_h0)

private theorem ec23643_5585_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_5585_1_485 e) (Nat.add ec23643_5585_1_447 ec23643_5585_1_453) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_5585_1_583 e (ec23643_5585_1_579 e)

private theorem ec23643_5585_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT (ec23643_5585_1_211 e) (ec23643_5585_1_358 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec23643_5585_1_358 e) (ec23643_5585_1_211 e) h

private theorem ec23643_5585_1_588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_211 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_358 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec23643_5585_1_211 e) (ec23643_5585_1_358 e) (ec23643_5585_1_587 e h) ((ec23643_5585_1_186 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_5585_1_200 (ec23643_5585_1_48 e) ec23643_5585_1_202 (ec23643_5585_1_4 e ec_h0)))

private theorem ec23643_5585_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (Nat.add ec23643_5585_1_92 ec23643_5585_1_194) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_250 e) (nat_lit 0) (ec23643_5585_1_41 ec23643_5585_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_5585_1_419 e)) (ec23643_5585_1_420 e ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_419 e) ec23643_5585_1_92 ec23643_5585_1_194 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_419 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_358 e) (nat_lit 0) ec23643_5585_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_5585_1_419 e)) (ec23643_5585_1_422 e (nat_lit 1) (ec23643_5585_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_5585_1_469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_211 e) (ec23643_5585_1_358 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec23643_5585_1_48 e) ec23643_5585_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 1))).1 (ec23643_5585_1_587 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5585_1_419 e) (ec23643_5585_1_358 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_5585_1_250 e)) ec23643_5585_1_62 ec23643_5585_1_152 (ec23643_5585_1_420 e (nat_lit 1) (ec23643_5585_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_5585_1_469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_419 e) (ec23643_5585_1_250 e) ec23643_5585_1_103 (nat_lit 2) (ec23643_5585_1_422 e ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_5585_1_358 e) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 0) (ec23643_5585_1_353 e))))

private theorem ec23643_5585_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_358 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_5585_1_358 e) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 1) (ec23643_5585_1_353 e) ((by decide +kernel))).1 (ec23643_5585_1_589 e h)

private theorem ec23643_5585_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT ec23643_5585_1_84 (ec23643_5585_1_207 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 240255036) ec23643_5585_1_111 (ec23643_5585_1_389 e) (Nat.add ec23643_5585_1_260 ec23643_5585_1_371) ec23643_5585_1_84 (ec23643_5585_1_207 e) (Nat.mul (nat_lit 60063724) ec23643_5585_1_149) (Nat.mul (nat_lit 5) ec23643_5585_1_183) (ec23643_5585_1_424 e (nat_lit 60063724) (ec23643_5585_1_502 e)) (ec23643_5585_1_411 e (ec23643_5585_1_199 e) ec23643_5585_1_183 (nat_lit 5) (ec23643_5585_1_405 e ec23643_5585_1_30 (ec23643_5585_1_199 e) (ec23643_5585_1_310 e) (ec23643_5585_1_466 e))) (nat_lit 0) ((by decide +kernel)) (ec23643_5585_1_412 e ec23643_5585_1_260 ec23643_5585_1_371 Bool.false Bool.true (ec23643_5585_1_414 e ec23643_5585_1_246 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_5585_1_407 e) ec23643_5585_1_68 ec23643_5585_1_78 ec23643_5585_1_188 ec23643_5585_1_170 (ec23643_5585_1_405 e ec23643_5585_1_59 ec23643_5585_1_68 (ec23643_5585_1_366 e) (ec23643_5585_1_408 e)) (ec23643_5585_1_424 e (nat_lit 4) (ec23643_5585_1_502 e)) ec23643_5585_1_286)) (ec23643_5585_1_412 e ec23643_5585_1_242 ec23643_5585_1_318 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_407 e) ec23643_5585_1_89 (ec23643_5585_1_261 e) ec23643_5585_1_173 ec23643_5585_1_180 (ec23643_5585_1_411 e ec23643_5585_1_50 ec23643_5585_1_134 (nat_lit 60063744) (ec23643_5585_1_405 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240255036)) (ec23643_5585_1_500 e))) (ec23643_5585_1_413 e (ec23643_5585_1_250 e) ec23643_5585_1_175 (nat_lit 5) (ec23643_5585_1_409 e ec23643_5585_1_8 (ec23643_5585_1_250 e) ec23643_5585_1_138 (ec23643_5585_1_480 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 525074472) ec23643_5585_1_66 (ec23643_5585_1_387 e) (Nat.add ec23643_5585_1_234 ec23643_5585_1_288) ec23643_5585_1_89 (ec23643_5585_1_261 e) (Nat.mul (nat_lit 60063744) ec23643_5585_1_102) (Nat.mul (nat_lit 5) ec23643_5585_1_168) (ec23643_5585_1_418 e (nat_lit 60063744) (ec23643_5585_1_497 e)) (ec23643_5585_1_401 e (ec23643_5585_1_250 e) ec23643_5585_1_168 (nat_lit 5) (ec23643_5585_1_397 e ec23643_5585_1_37 (ec23643_5585_1_250 e) (ec23643_5585_1_319 e) (ec23643_5585_1_393 e))) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_396 e) ec23643_5585_1_234 ec23643_5585_1_288 Bool.true Bool.true (ec23643_5585_1_398 e ec23643_5585_1_226 Bool.true (nat_lit 65535) (ec23643_5585_1_399 e ec23643_5585_1_71 (ec23643_5585_1_271 e) ec23643_5585_1_148 ec23643_5585_1_159 (ec23643_5585_1_401 e ec23643_5585_1_50 ec23643_5585_1_95 (nat_lit 1993) (ec23643_5585_1_397 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 525074472)) (ec23643_5585_1_475 e))) (ec23643_5585_1_400 e (ec23643_5585_1_259 e) ec23643_5585_1_123 (nat_lit 10) (ec23643_5585_1_394 e ec23643_5585_1_11 (ec23643_5585_1_259 e) ec23643_5585_1_122 (ec23643_5585_1_463 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8120) ec23643_5585_1_109 (ec23643_5585_1_431 e) (Nat.add ec23643_5585_1_258 ec23643_5585_1_372) ec23643_5585_1_71 (ec23643_5585_1_271 e) (Nat.mul (nat_lit 1993) ec23643_5585_1_139) (Nat.mul (nat_lit 10) ec23643_5585_1_185) (ec23643_5585_1_450 e (nat_lit 1993) (ec23643_5585_1_505 e)) (ec23643_5585_1_442 e (ec23643_5585_1_259 e) ec23643_5585_1_185 (nat_lit 10) (ec23643_5585_1_435 e ec23643_5585_1_38 (ec23643_5585_1_259 e) (ec23643_5585_1_379 e) (ec23643_5585_1_477 e))) (nat_lit 0) ((by decide +kernel)) (ec23643_5585_1_444 e ec23643_5585_1_258 ec23643_5585_1_372 Bool.true Bool.true (ec23643_5585_1_441 e ec23643_5585_1_42 ec23643_5585_1_70 ec23643_5585_1_196 ec23643_5585_1_164 (ec23643_5585_1_442 e ec23643_5585_1_20 ec23643_5585_1_192 (nat_lit 10) (ec23643_5585_1_435 e ec23643_5585_1_60 ec23643_5585_1_20 (ec23643_5585_1_426 e) (ec23643_5585_1_439 e))) (ec23643_5585_1_450 e (nat_lit 7) (ec23643_5585_1_505 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 108) ec23643_5585_1_57 ec23643_5585_1_312 (Nat.add ec23643_5585_1_222 ec23643_5585_1_235) ec23643_5585_1_42 ec23643_5585_1_70 (Nat.mul (nat_lit 10) ec23643_5585_1_166) (Nat.mul (nat_lit 7) ec23643_5585_1_96) (ec23643_5585_1_337 ec23643_5585_1_20 ec23643_5585_1_166 (nat_lit 10) (ec23643_5585_1_336 ec23643_5585_1_25 ec23643_5585_1_20 ec23643_5585_1_273 ec23643_5585_1_331)) (ec23643_5585_1_338 ec23643_5585_1_50 ec23643_5585_1_96 (nat_lit 7) (ec23643_5585_1_332 (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_5585_1_459)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec23643_5585_1_334 ec23643_5585_1_222 ec23643_5585_1_235 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_5585_1_334 ec23643_5585_1_216 ec23643_5585_1_70 ec23643_5585_1_176 ec23643_5585_1_141 (ec23643_5585_1_338 ec23643_5585_1_204 ec23643_5585_1_128 (nat_lit 10) (ec23643_5585_1_332 ec23643_5585_1_1 ec23643_5585_1_204 ec23643_5585_1_145 ec23643_5585_1_446)) (ec23643_5585_1_337 ec23643_5585_1_50 ec23643_5585_1_105 (nat_lit 7) (ec23643_5585_1_336 (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec23643_5585_1_459)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec23643_5585_1_26 ec23643_5585_1_275 (Nat.add ec23643_5585_1_133 ec23643_5585_1_98) ec23643_5585_1_216 ec23643_5585_1_70 (Nat.mul (nat_lit 10) ec23643_5585_1_110) (Nat.mul (nat_lit 7) ec23643_5585_1_54) (ec23643_5585_1_304 ec23643_5585_1_204 ec23643_5585_1_110 (nat_lit 10) (ec23643_5585_1_300 ec23643_5585_1_17 ec23643_5585_1_204 ec23643_5585_1_131 ec23643_5585_1_298)) (ec23643_5585_1_302 ec23643_5585_1_50 ec23643_5585_1_54 (nat_lit 7) (ec23643_5585_1_299 (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_5585_1_425)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_5585_1_297 ec23643_5585_1_212 ec23643_5585_1_83 ec23643_5585_1_133 ec23643_5585_1_98 (ec23643_5585_1_302 ec23643_5585_1_204 ec23643_5585_1_113 (nat_lit 100) (ec23643_5585_1_299 ec23643_5585_1_17 ec23643_5585_1_204 ec23643_5585_1_131 ec23643_5585_1_298)) (ec23643_5585_1_304 ec23643_5585_1_50 ec23643_5585_1_63 (nat_lit 70) (ec23643_5585_1_300 (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_5585_1_425)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec23643_5585_1_334 ec23643_5585_1_224 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 ec23643_5585_1_334 ec23643_5585_1_20 ec23643_5585_1_204 ec23643_5585_1_169 ec23643_5585_1_120 (ec23643_5585_1_332 ec23643_5585_1_25 ec23643_5585_1_20 ec23643_5585_1_273 ec23643_5585_1_331) (ec23643_5585_1_336 ec23643_5585_1_1 ec23643_5585_1_204 ec23643_5585_1_145 ec23643_5585_1_446) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))))) (ec23643_5585_1_444 e ec23643_5585_1_245 ec23643_5585_1_317 Bool.true Bool.false (ec23643_5585_1_443 e ec23643_5585_1_232 Bool.true (nat_lit 9) (ec23643_5585_1_441 e ec23643_5585_1_75 (ec23643_5585_1_360 e) ec23643_5585_1_162 ec23643_5585_1_174 (ec23643_5585_1_442 e ec23643_5585_1_50 ec23643_5585_1_146 (nat_lit 200) (ec23643_5585_1_435 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8120)) (ec23643_5585_1_503 e))) (ec23643_5585_1_436 e ec23643_5585_1_12 (ec23643_5585_1_360 e) ec23643_5585_1_129 (ec23643_5585_1_501 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec23643_5585_1_75 (ec23643_5585_1_220 e) (ec23643_5585_1_360 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 812) ec23643_5585_1_53 (ec23643_5585_1_329 e) (Nat.add ec23643_5585_1_238 ec23643_5585_1_230) ec23643_5585_1_75 (ec23643_5585_1_220 e) (Nat.mul (nat_lit 200) ec23643_5585_1_100) (ec23643_5585_1_81 ec23643_5585_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_351 e) ec23643_5585_1_50 ec23643_5585_1_100 (nat_lit 200) (ec23643_5585_1_354 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_5585_1_464 e))) (ec23643_5585_1_350 e ec23643_5585_1_5 (ec23643_5585_1_220 e) ec23643_5585_1_132 (ec23643_5585_1_455 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_351 e) ec23643_5585_1_238 ec23643_5585_1_230 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_5585_1_351 e) ec23643_5585_1_217 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_5585_1_351 e) ec23643_5585_1_86 (ec23643_5585_1_72 e) ec23643_5585_1_137 ec23643_5585_1_167 (ec23643_5585_1_356 e ec23643_5585_1_50 ec23643_5585_1_101 (nat_lit 100) (ec23643_5585_1_350 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_5585_1_464 e))) (ec23643_5585_1_354 e ec23643_5585_1_27 (ec23643_5585_1_72 e) (ec23643_5585_1_284 e) (ec23643_5585_1_355 e)) (ec23643_5585_1_91 ec23643_5585_1_209 (ec23643_5585_1_72 e) (ec23643_5585_1_91 ec23643_5585_1_197 ec23643_5585_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_5585_1_197 ec23643_5585_1_86 ec23643_5585_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_5585_1_209 ec23643_5585_1_197 ec23643_5585_1_203)) (ec23643_5585_1_323 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_5585_1_351 e) (ec23643_5585_1_114 e) (ec23643_5585_1_220 e) ec23643_5585_1_184 ec23643_5585_1_142 (ec23643_5585_1_356 e (ec23643_5585_1_72 e) ec23643_5585_1_156 (nat_lit 2) (ec23643_5585_1_350 e ec23643_5585_1_27 (ec23643_5585_1_72 e) (ec23643_5585_1_284 e) (ec23643_5585_1_355 e))) (ec23643_5585_1_354 e ec23643_5585_1_5 (ec23643_5585_1_220 e) ec23643_5585_1_132 (ec23643_5585_1_455 e)) (ec23643_5585_1_193 e)))) (ec23643_5585_1_588 e ec_h0 h)))) (ec23643_5585_1_443 e ec23643_5585_1_305 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5585_1_440 e) (ec23643_5585_1_360 e) (ec23643_5585_1_280 e) ec23643_5585_1_160 ec23643_5585_1_252 (ec23643_5585_1_435 e ec23643_5585_1_12 (ec23643_5585_1_360 e) ec23643_5585_1_129 (ec23643_5585_1_501 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_5585_1_440 e) (ec23643_5585_1_259 e) ec23643_5585_1_20 ec23643_5585_1_179 ec23643_5585_1_189 (ec23643_5585_1_436 e ec23643_5585_1_38 (ec23643_5585_1_259 e) (ec23643_5585_1_379 e) (ec23643_5585_1_477 e)) (ec23643_5585_1_436 e ec23643_5585_1_60 ec23643_5585_1_20 (ec23643_5585_1_426 e) (ec23643_5585_1_439 e))) (ec23643_5585_1_590 e h)))))))) (ec23643_5585_1_398 e ec23643_5585_1_279 Bool.true (nat_lit 9) (ec23643_5585_1_399 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_5585_1_259 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_5585_1_250 e) ec23643_5585_1_73) ec23643_5585_1_165 ec23643_5585_1_227 (ec23643_5585_1_401 e (ec23643_5585_1_259 e) ec23643_5585_1_136 (nat_lit 65536) (ec23643_5585_1_397 e ec23643_5585_1_11 (ec23643_5585_1_259 e) ec23643_5585_1_122 (ec23643_5585_1_463 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_5585_1_396 e) (ec23643_5585_1_250 e) ec23643_5585_1_73 ec23643_5585_1_163 ec23643_5585_1_144 (ec23643_5585_1_394 e ec23643_5585_1_37 (ec23643_5585_1_250 e) (ec23643_5585_1_319 e) (ec23643_5585_1_393 e)) (ec23643_5585_1_418 e (nat_lit 1048576) (ec23643_5585_1_497 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec23643_5585_1_250 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23643_5585_1_240 e)).1)))))) (ec23643_5585_1_414 e ec23643_5585_1_307 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5585_1_407 e) (ec23643_5585_1_250 e) (ec23643_5585_1_241 e) ec23643_5585_1_158 ec23643_5585_1_255 (ec23643_5585_1_405 e ec23643_5585_1_8 (ec23643_5585_1_250 e) ec23643_5585_1_138 (ec23643_5585_1_480 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_5585_1_407 e) (ec23643_5585_1_199 e) ec23643_5585_1_68 ec23643_5585_1_181 ec23643_5585_1_191 (ec23643_5585_1_409 e ec23643_5585_1_30 (ec23643_5585_1_199 e) (ec23643_5585_1_310 e) (ec23643_5585_1_466 e)) (ec23643_5585_1_409 e ec23643_5585_1_59 ec23643_5585_1_68 (ec23643_5585_1_366 e) (ec23643_5585_1_408 e))) (ec23643_5585_1_214 e)))))

private theorem ec23643_5585_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_79 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 28) ec23643_5585_1_24 (ec23643_5585_1_283 e) (Nat.add ec23643_5585_1_108 ec23643_5585_1_198) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_79 e) (nat_lit 0) (ec23643_5585_1_51 ec23643_5585_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_5585_1_309 e)) (ec23643_5585_1_311 e ec23643_5585_1_16 (ec23643_5585_1_79 e) (ec23643_5585_1_237 e) (ec23643_5585_1_313 e)) (nat_lit 5) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_309 e) ec23643_5585_1_108 ec23643_5585_1_198 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_5585_1_309 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_213 e) (nat_lit 0) ec23643_5585_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_5585_1_309 e)) (ec23643_5585_1_314 e (nat_lit 1) (ec23643_5585_1_213 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec23643_5585_1_429 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_199 e) (ec23643_5585_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 240254916) ec23643_5585_1_28 (ec23643_5585_1_268 e) (Nat.add ec23643_5585_1_205 ec23643_5585_1_154) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_199 e) (nat_lit 0) (ec23643_5585_1_45 ec23643_5585_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_5585_1_289 e)) (ec23643_5585_1_292 e ec23643_5585_1_10 (ec23643_5585_1_199 e) ec23643_5585_1_153 (ec23643_5585_1_293 e)) (nat_lit 4) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_289 e) ec23643_5585_1_205 ec23643_5585_1_154 Bool.true Bool.true (ec23643_5585_1_296 e ec23643_5585_1_84 (ec23643_5585_1_207 e) ec23643_5585_1_112 ec23643_5585_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_289 e) ec23643_5585_1_50 ec23643_5585_1_64 (nat_lit 60063724) (ec23643_5585_1_292 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240254916)) (ec23643_5585_1_423 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_289 e) (ec23643_5585_1_199 e) ec23643_5585_1_99 (nat_lit 5) (ec23643_5585_1_290 e ec23643_5585_1_10 (ec23643_5585_1_199 e) ec23643_5585_1_153 (ec23643_5585_1_293 e))) (ec23643_5585_1_591 e ec_h0 h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_5585_1_289 e) ec23643_5585_1_107 Bool.true (nat_lit 60063723) (ec23643_5585_1_296 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_5585_1_50 (nat_lit 0) ec23643_5585_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_5585_1_289 e)) (ec23643_5585_1_290 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240254916)) (ec23643_5585_1_423 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec23643_5585_1_199 e) (ec23643_5585_1_213 e) (ec23643_5585_1_143 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5585_1_309 e) (ec23643_5585_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec23643_5585_1_79 e)) ec23643_5585_1_58 ec23643_5585_1_151 (ec23643_5585_1_311 e (nat_lit 1) (ec23643_5585_1_213 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec23643_5585_1_429 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_5585_1_309 e) (ec23643_5585_1_79 e) ec23643_5585_1_97 (nat_lit 6) (ec23643_5585_1_314 e ec23643_5585_1_16 (ec23643_5585_1_79 e) (ec23643_5585_1_237 e) (ec23643_5585_1_313 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_5585_1_213 e) (ec23643_5585_1_79 e) Bool.false (nat_lit 6) (nat_lit 0) (ec23643_5585_1_229 e))))

private theorem ec23643_5585_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 6071600) ec23643_5585_1_239 (ec23643_5585_1_481 e) (Nat.add ec23643_5585_1_498 ec23643_5585_1_504) (ec23643_5585_1_493 e ec23643_5585_1_498 ec23643_5585_1_504 Bool.true Bool.true (ec23643_5585_1_493 e ec23643_5585_1_456 ec23643_5585_1_470 Bool.true Bool.false (ec23643_5585_1_493 e ec23643_5585_1_386 ec23643_5585_1_415 Bool.false Bool.true (ec23643_5585_1_494 e ec23643_5585_1_376 Bool.false (nat_lit 12799) (ec23643_5585_1_555 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec23643_5585_1_79 e) (ec23643_5585_1_48 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec23643_5585_1_35 e) (ec23643_5585_1_15 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.b_le (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e))) (ec23643_5585_1_592 e ec_h0 h)))) (ec23643_5585_1_581 e)) (ec23643_5585_1_586 e)) (ec23643_5585_1_585 e ec_h0 (ec23643_5585_1_493 e ec23643_5585_1_457 ec23643_5585_1_465 Bool.true Bool.false (ec23643_5585_1_493 e ec23643_5585_1_433 ec23643_5585_1_385 Bool.false Bool.true (ec23643_5585_1_494 e ec23643_5585_1_432 Bool.false (nat_lit 12799) (ec23643_5585_1_558 e (ec23643_5585_1_590 e h))) (ec23643_5585_1_494 e ec23643_5585_1_374 Bool.true (nat_lit 12799) (ec23643_5585_1_556 e (ec23643_5585_1_588 e ec_h0 h)))) (ec23643_5585_1_493 e ec23643_5585_1_445 ec23643_5585_1_430 Bool.false Bool.false (ec23643_5585_1_494 e ec23643_5585_1_438 Bool.false (nat_lit 12799) (ec23643_5585_1_553 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_5585_1_213 e) (ec23643_5585_1_79 e) Bool.false (nat_lit 6) (nat_lit 1) (ec23643_5585_1_229 e) ((by decide +kernel))).1 (ec23643_5585_1_592 e ec_h0 h)))) (ec23643_5585_1_494 e ec23643_5585_1_428 Bool.false (nat_lit 12799) (ec23643_5585_1_575 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec23643_5585_1_250 e) (ec23643_5585_1_199 e) (ec23643_5585_1_589 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec23643_5585_1_65 (ec23643_5585_1_369 e) (Nat.add ec23643_5585_1_265 ec23643_5585_1_225) (ec23643_5585_1_250 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_5585_1_199 e)) (ec23643_5585_1_77 (nat_lit 1)) (Nat.mul (nat_lit 2) ec23643_5585_1_124) (ec23643_5585_1_383 e (nat_lit 1) (ec23643_5585_1_250 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec23643_5585_1_472 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_381 e) (ec23643_5585_1_199 e) ec23643_5585_1_124 (nat_lit 2) (ec23643_5585_1_380 e ec23643_5585_1_13 (ec23643_5585_1_199 e) (ec23643_5585_1_276 e) (ec23643_5585_1_458 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_5585_1_381 e) ec23643_5585_1_265 ec23643_5585_1_225 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_5585_1_381 e) (ec23643_5585_1_250 e) (ec23643_5585_1_241 e) ec23643_5585_1_94 ec23643_5585_1_219 (ec23643_5585_1_380 e (nat_lit 1) (ec23643_5585_1_250 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec23643_5585_1_472 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_5585_1_381 e) (ec23643_5585_1_199 e) ec23643_5585_1_68 ec23643_5585_1_121 ec23643_5585_1_161 (ec23643_5585_1_473 e) (ec23643_5585_1_383 e ec23643_5585_1_33 ec23643_5585_1_68 (ec23643_5585_1_349 e) (ec23643_5585_1_378 e))) (ec23643_5585_1_214 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_5585_1_381 e) ec23643_5585_1_68 (ec23643_5585_1_199 e) ec23643_5585_1_177 ec23643_5585_1_121 (ec23643_5585_1_380 e ec23643_5585_1_33 ec23643_5585_1_68 (ec23643_5585_1_349 e) (ec23643_5585_1_378 e)) (ec23643_5585_1_473 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 240254936) ec23643_5585_1_52 (ec23643_5585_1_322 e) (Nat.add ec23643_5585_1_236 ec23643_5585_1_282) ec23643_5585_1_68 (ec23643_5585_1_199 e) (ec23643_5585_1_69 ec23643_5585_1_39) (ec23643_5585_1_82 ec23643_5585_1_2) (ec23643_5585_1_342 e ec23643_5585_1_39 ec23643_5585_1_68 (ec23643_5585_1_270 e) (ec23643_5585_1_344 e)) (ec23643_5585_1_343 e ec23643_5585_1_2 (ec23643_5585_1_199 e) ec23643_5585_1_147 (ec23643_5585_1_448 e)) (nat_lit 4) ((by decide +kernel)) Bool.true (ec23643_5585_1_348 e ec23643_5585_1_236 ec23643_5585_1_282 Bool.false Bool.true (ec23643_5585_1_346 e ec23643_5585_1_218 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_5585_1_340 e) ec23643_5585_1_68 ec23643_5585_1_78 ec23643_5585_1_157 ec23643_5585_1_125 (ec23643_5585_1_343 e ec23643_5585_1_39 ec23643_5585_1_68 (ec23643_5585_1_270 e) (ec23643_5585_1_344 e)) (ec23643_5585_1_345 e ec23643_5585_1_50 ec23643_5585_1_93 (nat_lit 4) (ec23643_5585_1_468 e)) ec23643_5585_1_286)) (ec23643_5585_1_348 e ec23643_5585_1_221 ec23643_5585_1_178 Bool.true Bool.true (ec23643_5585_1_347 e ec23643_5585_1_84 (ec23643_5585_1_207 e) ec23643_5585_1_126 ec23643_5585_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_5585_1_340 e) ec23643_5585_1_50 ec23643_5585_1_106 (nat_lit 60063724) (ec23643_5585_1_343 e (nat_lit 1) ec23643_5585_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240254936)) (ec23643_5585_1_461 e))) (ec23643_5585_1_345 e (ec23643_5585_1_199 e) ec23643_5585_1_140 (nat_lit 5) (ec23643_5585_1_342 e ec23643_5585_1_2 (ec23643_5585_1_199 e) ec23643_5585_1_147 (ec23643_5585_1_448 e))) (ec23643_5585_1_591 e ec_h0 h)) (ec23643_5585_1_346 e ec23643_5585_1_150 Bool.true (nat_lit 60063703) (ec23643_5585_1_347 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_5585_1_50 (nat_lit 0) ec23643_5585_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_5585_1_340 e)) (ec23643_5585_1_468 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma family_height_s841_oai (hw : w.Valid) {v : Emb qbar} {d : ℝ} (hb : v.arch 1 ≤ d)
    (hd : Apt w z v.cHom d) {x} (hx : UnitBound x) :
    MatSmall ((e.s:ℝ)^2*w.H*d) (family w z v.cHom x).full := by
  have h0 := (v.arch_nonneg zero_le_one).trans hb
  have hfee : Fee (completedAt v.base) (v.arch 1) := by
    unfold arch
    split
    · exact fee_one
    · rename_i h
      exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩
  have hq := charge_floor_s841 hw
  have ht : e.toll (e.ℓ*d) (v.arch 1) ≤ w.H*d := by
    apply le_trans (b := e.toll e.ℓ 1 * d)
    · unfold toll
      simp only [mul_assoc, add_mul, one_mul]
      have := e.padding_nonneg
      gcongr
    · exact mul_le_mul_of_nonneg_right ((e.toll_to_quota_s841 e.ell_le_cap).trans hq) h0
  have h := (hd x hx).ops hfee (mul_nonneg e.ell_pos.le h0) ht le_rfl
  refine (h.full hfee).mono ?_
  change e.recipe.length * (_ + e.bits * _) ≤ _
  have hc : e.bits * v.arch 1 ≤ w.H*d := mul_le_mul (e.bits_le_quota.trans hq) hb
    (v.arch_nonneg zero_le_one) (e.quota_pos.le.trans hq)
  apply le_trans (b := e.recipe.length * (w.H*d + w.H*d))
  · gcongr
  rw [← two_mul, ← mul_assoc, mul_assoc _ w.H d, recipe_length_s841]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (e.quota_pos.le.trans hq) h0)
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) (ec23643_5585_1_593 e ec_h0)))

/-! ## The mobile obstruction -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.family_height_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.family_height_s841_oai
