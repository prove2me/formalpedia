-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23862_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:53:56.133627+00:00
-- url     : https://prove2.me/submissions/e3e809fc-363a-41c3-9491-a427fcae6256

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
import Definitions.hex_f0.hex_3e.Def_OAIQ841OZ025
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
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
import Theorems.hex_99.hex_f4.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18233_s841
import Theorems.hex_4e.hex_7b.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_20098_s841
import Theorems.hex_2d.hex_64.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_20120_s841
import Theorems.hex_05.hex_ff.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23115_s841
import Theorems.hex_ef.hex_cd.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23128_s841
import Theorems.hex_ff.hex_0f.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23157_s841
import Theorems.hex_b9.hex_ee.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23527_s841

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

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = k ⋆ₗ K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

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

theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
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

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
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

private theorem ec53842_1252_1_368 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_1252_1_332 (nat_lit 0)

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_568 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_1252_1_513

private theorem ec53842_1252_1_588 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec53842_1252_1_368 (nat_lit 8)

private theorem ec53842_1252_1_593 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_1252_1_368 (nat_lit 1)

private theorem ec53842_1252_1_595 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec53842_1252_1_482 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_1252_1_482

private theorem ec53842_1252_1_608 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_1252_1_368 (nat_lit 64)

private theorem ec53842_1252_1_653 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s ec53842_1252_1_519 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_742 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_776 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_794 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_1252_1_378 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_803 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s ec53842_1252_1_378 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_826 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_845 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_519 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_850 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_519) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_519

private theorem ec53842_1252_1_910 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_1252_1_576

private theorem ec53842_1252_1_924 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_1050 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1096 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s ec53842_1252_1_647 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1266 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec53842_1252_1_647 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1310 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 → @LE.le Real Real.instLE ec53842_1252_1_984 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984

private theorem ec53842_1252_1_1315 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 → @LT.lt Real Real.instLT ec53842_1252_1_923 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923

private theorem ec53842_1252_1_1795 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_1809 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_1819 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_1829 :
    @LE.le Real Real.instLE ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_2929 :
    @Eq Real ec53842_1252_1_923 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_1252_1_923 ec53842_1252_1_576 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_482)

private theorem ec53842_1252_1_4053 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_923 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2929

private theorem ec53842_1252_1_4677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_664 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

private theorem ec53842_1252_1_4685 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_664 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

private theorem ec53842_1252_1_4694 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 ec53842_1252_1_664 ec53842_1252_1_3912 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

private theorem ec53842_1252_1_4705 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

private theorem ec53842_1252_1_4731 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4687 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4687 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4687

private theorem ec53842_1252_1_4766 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4687 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4687 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4687

private theorem ec53842_1252_1_4829 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4687 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4687 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_4687

private theorem ec53842_1252_1_4864 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_1252_1_4813 → @LE.le Real Real.instLE x ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_1252_1_4813

private theorem ec53842_1252_1_4867 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_1252_1_4813 → @LE.le Real Real.instLE y ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_1252_1_4813

private theorem ec53842_1252_1_4870 :
    @LE.le Real Real.instLE ec53842_1252_1_4813 ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_1252_1_4813

private theorem ec53842_1252_1_4977 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_1252_1_4813

private theorem ec53842_1252_1_4993 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 n x → @LT.lt Real Real.instLT ec53842_1252_1_4813 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_1252_1_4813

private theorem ec53842_1252_1_4994 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_1252_1_4813 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_1252_1_4813) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_1252_1_4813) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_1252_1_4813 (nat_lit 1048576)

private theorem ec53842_1252_1_4996 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 → @LT.lt Real Real.instLT ec53842_1252_1_4813 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813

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

private theorem ec53842_1252_1_5802 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 ec53842_1252_1_1164 ec53842_1252_1_5025 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

private theorem ec53842_1252_1_5830 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1164 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

private theorem ec53842_1252_1_5839 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

private theorem ec53842_1252_1_5844 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1164 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

private theorem ec53842_1252_1_5883 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5886 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5888 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5894 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5895 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5901 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 ec53842_1252_1_672 ec53842_1252_1_5328 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

private theorem ec53842_1252_1_5931 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_733 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

private theorem ec53842_1252_1_5954 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

private theorem ec53842_1252_1_5981 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_672 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

private theorem ec53842_1252_1_5992 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

private theorem ec53842_1252_1_6000 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_733 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

private theorem ec53842_1252_1_6001 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_672 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

private theorem ec53842_1252_1_6018 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 ec53842_1252_1_733 ec53842_1252_1_5320 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

private theorem ec53842_1252_1_6026 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5994 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5994 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5994

private theorem ec53842_1252_1_6027 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5994 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5994

private theorem ec53842_1252_1_6028 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5994

private theorem ec53842_1252_1_6030 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5988 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5988 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5988

private theorem ec53842_1252_1_6035 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5988 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5988 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5988

private theorem ec53842_1252_1_6404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  ec53842_1252_1_755 ec53842_1252_1_5910

private theorem ec53842_1252_1_6414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 ec53842_1252_1_378 ec53842_1252_1_5910 :=
  ec53842_1252_1_803 ec53842_1252_1_5910

private theorem ec53842_1252_1_6424 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  ec53842_1252_1_789 ec53842_1252_1_5910

private theorem ec53842_1252_1_6982 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) ec53842_1252_1_1654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576)) (Nat.mul n ec53842_1252_1_1654) :=
  ec53842_1252_1_5888 ec53842_1252_1_576 ec53842_1252_1_1654

private theorem ec53842_1252_1_7169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_753 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

private theorem ec53842_1252_1_7186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 ec53842_1252_1_753 ec53842_1252_1_6650 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

private theorem ec53842_1252_1_7208 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_753 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

private theorem ec53842_1252_1_7216 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

private theorem ec53842_1252_1_7222 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_7179

private theorem ec53842_1252_1_7237 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_7179

private theorem ec53842_1252_1_7242 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7179 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_7179

private theorem ec53842_1252_1_8481 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 ec53842_1252_1_399 ec53842_1252_1_2745 :=
  ec53842_1252_1_4705 ec53842_1252_1_399 ec53842_1252_1_328 ec53842_1252_1_2745 ec53842_1252_1_4694

private theorem ec53842_1252_1_8871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_1670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039

private theorem ec53842_1252_1_8897 :
    @LE.le Real Real.instLE ec53842_1252_1_3971 ec53842_1252_1_4813 :=
  ec53842_1252_1_4867 ec53842_1252_1_960 ec53842_1252_1_3971 ec53842_1252_1_4870

private theorem ec53842_1252_1_9414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 ec53842_1252_1_819 ec53842_1252_1_3886 :=
  ec53842_1252_1_5839 ec53842_1252_1_819 ec53842_1252_1_331 ec53842_1252_1_3886 ec53842_1252_1_5802

private theorem ec53842_1252_1_9538 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 ec53842_1252_1_420 ec53842_1252_1_4415 :=
  ec53842_1252_1_5954 ec53842_1252_1_420 ec53842_1252_1_327 ec53842_1252_1_4415 ec53842_1252_1_5901

private theorem ec53842_1252_1_9543 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 ec53842_1252_1_377 ec53842_1252_1_4434 :=
  ec53842_1252_1_5992 ec53842_1252_1_377 ec53842_1252_1_328 ec53842_1252_1_4434 ec53842_1252_1_6018

private theorem ec53842_1252_1_9672 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 ec53842_1252_1_211 ec53842_1252_1_1601 :=
  ec53842_1252_1_4705 ec53842_1252_1_211 ec53842_1252_1_331 ec53842_1252_1_1601 ec53842_1252_1_8481

private theorem ec53842_1252_1_9927 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 ec53842_1252_1_85 ec53842_1252_1_1697 :=
  ec53842_1252_1_826 ec53842_1252_1_5910 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414

private theorem ec53842_1252_1_10322 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 ec53842_1252_1_444 ec53842_1252_1_2728 :=
  ec53842_1252_1_7216 ec53842_1252_1_444 ec53842_1252_1_4813 ec53842_1252_1_2728 ec53842_1252_1_7186

private theorem ec53842_1252_1_10462 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 ec53842_1252_1_396 ec53842_1252_1_2741 :=
  ec53842_1252_1_5839 ec53842_1252_1_396 ec53842_1252_1_327 ec53842_1252_1_2741 ec53842_1252_1_9414

private theorem ec53842_1252_1_10567 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 ec53842_1252_1_224 ec53842_1252_1_1390 :=
  ec53842_1252_1_5954 ec53842_1252_1_224 ec53842_1252_1_2813 ec53842_1252_1_1390 ec53842_1252_1_9538

private theorem ec53842_1252_1_10569 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 ec53842_1252_1_91 ec53842_1252_1_1651 :=
  ec53842_1252_1_5992 ec53842_1252_1_91 ec53842_1252_1_2813 ec53842_1252_1_1651 ec53842_1252_1_9543

private theorem ec53842_1252_1_10872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 ec53842_1252_1_243 ec53842_1252_1_1759 :=
  ec53842_1252_1_5839 ec53842_1252_1_243 ec53842_1252_1_326 ec53842_1252_1_1759 ec53842_1252_1_10462

private theorem ec53842_1252_1_10892 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 ec53842_1252_1_59 ec53842_1252_1_1501 :=
  ec53842_1252_1_7216 ec53842_1252_1_59 ec53842_1252_1_326 ec53842_1252_1_1501 ec53842_1252_1_10322

private theorem ec53842_1252_1_11063 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1164 (nat_lit 1)) :=
  ec53842_1252_1_5830 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400)) ec53842_1252_1_10872

private theorem ec53842_1252_1_11549 :
    @LT.lt Real Real.instLT ec53842_1252_1_3043 ec53842_1252_1_917 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (Nat.add ec53842_1252_1_1386 ec53842_1252_1_1256) ec53842_1252_1_3043 ec53842_1252_1_917 (Nat.mul (nat_lit 10) ec53842_1252_1_1127) (Nat.mul (nat_lit 7) ec53842_1252_1_752) (ec53842_1252_1_5160 ec53842_1252_1_2813 ec53842_1252_1_1127 (nat_lit 10) (ec53842_1252_1_5036 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5065 ec53842_1252_1_576 ec53842_1252_1_752 (nat_lit 7) (ec53842_1252_1_5047 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5049 ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_1386 ec53842_1252_1_1256 (ec53842_1252_1_5065 ec53842_1252_1_2813 ec53842_1252_1_1155 (nat_lit 100) (ec53842_1252_1_5047 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5160 ec53842_1252_1_576 ec53842_1252_1_709 (nat_lit 70) (ec53842_1252_1_5036 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_1252_1_11637 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 (ec53842_1252_1_794 ec53842_1252_1_5910 ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_6416) (ec53842_1252_1_6404 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_6416 ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_6416 ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_6416 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_6416) (ec53842_1252_1_6424 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9927) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_6416 ec53842_1252_1_965 ec53842_1252_1_4813 ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_6416 ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_6404 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9927)) (ec53842_1252_1_6424 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414) (ec53842_1252_1_4994 ec53842_1252_1_576 (ec53842_1252_1_4864 ec53842_1252_1_960 ec53842_1252_1_3971 ec53842_1252_1_4870)).1)))

private theorem ec53842_1252_1_11701 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 (Nat.add ec53842_1252_1_4146 ec53842_1252_1_7746) (Bool.or Bool.true Bool.true) :=
  ec53842_1252_1_5894 ec53842_1252_1_4146 ec53842_1252_1_7746 Bool.true Bool.true (ec53842_1252_1_5895 ec53842_1252_1_3958 Bool.true (nat_lit 19199) (ec53842_1252_1_5883 ec53842_1252_1_998 ec53842_1252_1_562 ec53842_1252_1_2031 ec53842_1252_1_2448 (ec53842_1252_1_6982 (nat_lit 69) ec53842_1252_1_11063) (ec53842_1252_1_5886 ec53842_1252_1_327 ec53842_1252_1_2278 (nat_lit 100) (ec53842_1252_1_5844 ec53842_1252_1_396 ec53842_1252_1_327 ec53842_1252_1_2741 ec53842_1252_1_9414)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 (Nat.add ec53842_1252_1_3290 ec53842_1252_1_3580) ec53842_1252_1_998 ec53842_1252_1_562 (Nat.mul (nat_lit 69) ec53842_1252_1_1129) (Nat.mul (nat_lit 100) ec53842_1252_1_1996) (ec53842_1252_1_6035 ec53842_1252_1_576 ec53842_1252_1_1129 (nat_lit 69) (ec53842_1252_1_5981 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_1252_1_10567)) (ec53842_1252_1_6030 ec53842_1252_1_327 ec53842_1252_1_1996 (nat_lit 100) (ec53842_1252_1_6001 ec53842_1252_1_420 ec53842_1252_1_327 ec53842_1252_1_4415 ec53842_1252_1_5901)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5988 ec53842_1252_1_3290 ec53842_1252_1_3580 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5988 ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_1363 ec53842_1252_1_1868 (ec53842_1252_1_6030 ec53842_1252_1_576 ec53842_1252_1_1100 (nat_lit 69) (ec53842_1252_1_6001 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_1252_1_10567)) (ec53842_1252_1_6035 ec53842_1252_1_2813 ec53842_1252_1_1761 (nat_lit 100) (ec53842_1252_1_5981 ec53842_1252_1_224 ec53842_1252_1_2813 ec53842_1252_1_1390 ec53842_1252_1_9538)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5988 ec53842_1252_1_3252 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_5988 ec53842_1252_1_2813 ec53842_1252_1_327 ec53842_1252_1_1615 ec53842_1252_1_2006 (ec53842_1252_1_6001 ec53842_1252_1_224 ec53842_1252_1_2813 ec53842_1252_1_1390 ec53842_1252_1_9538) (ec53842_1252_1_5981 ec53842_1252_1_420 ec53842_1252_1_327 ec53842_1252_1_4415 ec53842_1252_1_5901) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53842_1252_1_5894 ec53842_1252_1_4324 ec53842_1252_1_5621 Bool.true Bool.false (ec53842_1252_1_5895 ec53842_1252_1_4061 Bool.true (nat_lit 99) (ec53842_1252_1_5883 ec53842_1252_1_902 ec53842_1252_1_566 ec53842_1252_1_1888 ec53842_1252_1_2645 (ec53842_1252_1_6982 (nat_lit 20493) ec53842_1252_1_11063) (ec53842_1252_1_5886 ec53842_1252_1_331 ec53842_1252_1_2475 (nat_lit 6400) (ec53842_1252_1_5844 ec53842_1252_1_819 ec53842_1252_1_331 ec53842_1252_1_3886 ec53842_1252_1_5802)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 (Nat.add ec53842_1252_1_3794 ec53842_1252_1_3775) ec53842_1252_1_902 ec53842_1252_1_566 (Nat.mul (nat_lit 20493) ec53842_1252_1_1262) (Nat.mul (nat_lit 6400) ec53842_1252_1_1419) (ec53842_1252_1_4829 ec53842_1252_1_576 ec53842_1252_1_1262 (nat_lit 20493) (ec53842_1252_1_4677 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_1252_1_9672)) (ec53842_1252_1_4766 ec53842_1252_1_331 ec53842_1252_1_1419 (nat_lit 6400) (ec53842_1252_1_4685 ec53842_1252_1_211 ec53842_1252_1_331 ec53842_1252_1_1601 ec53842_1252_1_8481)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_4687 ec53842_1252_1_3794 ec53842_1252_1_3775 Bool.true Bool.false (ec53842_1252_1_4731 ec53842_1252_1_3475 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4687 ec53842_1252_1_902 ec53842_1252_1_584 ec53842_1252_1_1398 ec53842_1252_1_2130 (ec53842_1252_1_4766 ec53842_1252_1_576 ec53842_1252_1_1017 (nat_lit 20493) (ec53842_1252_1_4685 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_1252_1_9672)) (ec53842_1252_1_4829 ec53842_1252_1_328 ec53842_1252_1_1839 (nat_lit 12800) (ec53842_1252_1_4677 ec53842_1252_1_399 ec53842_1252_1_328 ec53842_1252_1_2745 ec53842_1252_1_4694)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 (Nat.add ec53842_1252_1_3559 ec53842_1252_1_3990) ec53842_1252_1_902 ec53842_1252_1_584 (Nat.mul (nat_lit 20493) ec53842_1252_1_1291) (Nat.mul (nat_lit 12800) ec53842_1252_1_1837) (ec53842_1252_1_6027 ec53842_1252_1_576 ec53842_1252_1_1291 (nat_lit 20493) (ec53842_1252_1_5931 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_1252_1_10569)) (ec53842_1252_1_6028 ec53842_1252_1_328 ec53842_1252_1_1837 (nat_lit 12800) (ec53842_1252_1_6000 ec53842_1252_1_377 ec53842_1252_1_328 ec53842_1252_1_4434 ec53842_1252_1_6018)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5994 ec53842_1252_1_3559 ec53842_1252_1_3990 Bool.true Bool.false (ec53842_1252_1_6026 ec53842_1252_1_3273 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5994 ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_1569 ec53842_1252_1_1880 (ec53842_1252_1_6028 ec53842_1252_1_576 ec53842_1252_1_1105 (nat_lit 69) (ec53842_1252_1_6000 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_1252_1_10569)) (ec53842_1252_1_6027 ec53842_1252_1_2813 ec53842_1252_1_1362 (nat_lit 100) (ec53842_1252_1_5931 ec53842_1252_1_91 ec53842_1252_1_2813 ec53842_1252_1_1651 ec53842_1252_1_9543)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)) (ec53842_1252_1_6026 ec53842_1252_1_3737 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53842_1252_1_2813) ec53842_1252_1_628 ec53842_1252_1_2040 ec53842_1252_1_2193 (ec53842_1252_1_6028 ec53842_1252_1_2813 ec53842_1252_1_1679 (nat_lit 594) (ec53842_1252_1_6000 ec53842_1252_1_91 ec53842_1252_1_2813 ec53842_1252_1_1651 ec53842_1252_1_9543)) (ec53842_1252_1_6027 ec53842_1252_1_328 ec53842_1252_1_1861 (nat_lit 256) (ec53842_1252_1_5931 ec53842_1252_1_377 ec53842_1252_1_328 ec53842_1252_1_4434 ec53842_1252_1_6018)) ec53842_1252_1_1809.1)))))) (ec53842_1252_1_4731 ec53842_1252_1_3504 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4687 ec53842_1252_1_618 ec53842_1252_1_331 ec53842_1252_1_2285 ec53842_1252_1_1728 (ec53842_1252_1_4766 ec53842_1252_1_328 ec53842_1252_1_2018 (nat_lit 2) (ec53842_1252_1_4685 ec53842_1252_1_399 ec53842_1252_1_328 ec53842_1252_1_2745 ec53842_1252_1_4694)) (ec53842_1252_1_4677 ec53842_1252_1_211 ec53842_1252_1_331 ec53842_1252_1_1601 ec53842_1252_1_8481) ec53842_1252_1_924)))))) (ec53842_1252_1_5895 ec53842_1252_1_5335 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_5853 ec53842_1252_1_1683 ec53842_1252_1_326 ec53842_1252_1_4220 ec53842_1252_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 ec53842_1252_1_5853 ec53842_1252_1_572 ec53842_1252_1_331 ec53842_1252_1_2500 ec53842_1252_1_2531 (ec53842_1252_1_5888 ec53842_1252_1_327 ec53842_1252_1_2260 (nat_lit 3) (ec53842_1252_1_5830 ec53842_1252_1_396 ec53842_1252_1_327 ec53842_1252_1_2741 ec53842_1252_1_9414)) (ec53842_1252_1_5830 ec53842_1252_1_819 ec53842_1252_1_331 ec53842_1252_1_3886 ec53842_1252_1_5802)) (ec53842_1252_1_5844 ec53842_1252_1_243 ec53842_1252_1_326 ec53842_1252_1_1759 ec53842_1252_1_10462) ec53842_1252_1_1819)))

private theorem ec53842_1252_1_11704 :
    @LT.lt Real Real.instLT ec53842_1252_1_944 ec53842_1252_1_592 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 (Nat.add ec53842_1252_1_4146 ec53842_1252_1_7746) ec53842_1252_1_944 ec53842_1252_1_592 (Nat.mul (nat_lit 33741) ec53842_1252_1_1609) (Nat.mul (nat_lit 6400) ec53842_1252_1_1835) (ec53842_1252_1_5886 ec53842_1252_1_576 ec53842_1252_1_1609 (nat_lit 33741) (ec53842_1252_1_5844 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400)) ec53842_1252_1_10872)) (ec53842_1252_1_5888 ec53842_1252_1_326 ec53842_1252_1_1835 (nat_lit 6400) (ec53842_1252_1_5830 ec53842_1252_1_243 ec53842_1252_1_326 ec53842_1252_1_1759 ec53842_1252_1_10462)) (nat_lit 99) (@Eq.refl Bool Bool.true) ec53842_1252_1_11701

private theorem ec53842_1252_1_11706 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.add ec53842_1252_1_1369 ec53842_1252_1_1960) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_7179 ec53842_1252_1_944 ec53842_1252_1_592 ec53842_1252_1_1369 ec53842_1252_1_1960 (ec53842_1252_1_7222 ec53842_1252_1_576 ec53842_1252_1_1093 (nat_lit 33741) (ec53842_1252_1_7169 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464)) ec53842_1252_1_10892)) (ec53842_1252_1_7242 ec53842_1252_1_326 ec53842_1252_1_1774 (nat_lit 6400) (ec53842_1252_1_7208 ec53842_1252_1_59 ec53842_1252_1_326 ec53842_1252_1_1501 ec53842_1252_1_10322)) ec53842_1252_1_11704

private theorem ec53842_1252_1_11708 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_1252_1_3163) Bool.true :=
  ec53842_1252_1_7237 ec53842_1252_1_3163 Bool.true (nat_lit 1048575) ec53842_1252_1_11706

private theorem ec53842_1252_1_11709 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 ec53842_1252_1_3787 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.add ec53842_1252_1_3570 ec53842_1252_1_3787) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_7179 ec53842_1252_1_3570 ec53842_1252_1_3787 Bool.true Bool.false ec53842_1252_1_11708

private theorem ec53842_1252_1_11710 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.add ec53842_1252_1_3570 ec53842_1252_1_3787) (Bool.or Bool.true Bool.false) :=
  ec53842_1252_1_11709 (ec53842_1252_1_7237 ec53842_1252_1_3518 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_7179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_326) ec53842_1252_1_4813 ec53842_1252_1_2092 ec53842_1252_1_1954 (ec53842_1252_1_7222 ec53842_1252_1_326 ec53842_1252_1_1543 (nat_lit 1048576) (ec53842_1252_1_7169 ec53842_1252_1_59 ec53842_1252_1_326 ec53842_1252_1_1501 ec53842_1252_1_10322)) (ec53842_1252_1_7208 ec53842_1252_1_444 ec53842_1252_1_4813 ec53842_1252_1_2728 ec53842_1252_1_7186) (ec53842_1252_1_4994 ec53842_1252_1_326 (ec53842_1252_1_4867 ec53842_1252_1_3276 ec53842_1252_1_625 ec53842_1252_1_8897)).1))

private theorem ec53842_1252_1_11711 :
    @LT.lt Real Real.instLT ec53842_1252_1_993 ec53842_1252_1_5001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 (Nat.add ec53842_1252_1_3570 ec53842_1252_1_3787) ec53842_1252_1_993 ec53842_1252_1_5001 (Nat.mul (nat_lit 138203136) ec53842_1252_1_1007) (Nat.mul (nat_lit 25) ec53842_1252_1_2100) (ec53842_1252_1_7242 ec53842_1252_1_576 ec53842_1252_1_1007 (nat_lit 138203136) (ec53842_1252_1_7208 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464)) ec53842_1252_1_10892)) (ec53842_1252_1_7222 ec53842_1252_1_4813 ec53842_1252_1_2100 (nat_lit 25) (ec53842_1252_1_7169 ec53842_1252_1_444 ec53842_1252_1_4813 ec53842_1252_1_2728 ec53842_1252_1_7186)) (nat_lit 255) (@Eq.refl Bool Bool.true) ec53842_1252_1_11710

private theorem ec53842_1252_1_11738 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (@LT.lt Real Real.instLT (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11739 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_10674 ι ec_h0 c) ec53842_1252_1_2204) ec53842_1252_1_4230)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.2

private theorem ec53842_1252_1_11797 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11739 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11867 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11797 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11897 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 (ec53842_1252_1_11744 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (ec53842_1252_1_11744 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_568 (ec53842_1252_1_11744 s)

private theorem ec53842_1252_1_11919 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11936 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11867 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_12040 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11912 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11912 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11912 s)

private theorem ec53842_1252_1_12053 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).2

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12083 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_12039 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12039 s)

private theorem ec53842_1252_1_12190 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12039 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12039 s)

private theorem ec53842_1252_1_12229 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12274 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12096 s)) (ec53842_1252_1_12096 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12096 s)

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12313 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11895 k)).2.1

private theorem ec53842_1252_1_12381 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12169 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12409 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12169 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_608 (ec53842_1252_1_12169 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12460 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12241 s)) (ec53842_1252_1_12241 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12241 s)

private theorem ec53842_1252_1_12476 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_507 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12574 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12476 s).2.1

private theorem ec53842_1252_1_12838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec53842_1252_1_452 (ec53842_1252_1_12669 ι ec_h0 d))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec53842_1252_1_452) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53842_1252_1_452 (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_12925 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_5022 (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_5022 (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 ec53842_1252_1_5371 ec53842_1252_1_5850 k (ec53842_1252_1_11936 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_12978 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (ec53842_1252_1_12825 ι ec_h0 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12825 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12825 ι ec_h0 d)

private theorem ec53842_1252_1_12997 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11923 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11923 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11923 s)).2.1 (ec53842_1252_1_11738 s ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 15000))).1

private theorem ec53842_1252_1_13074 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (ec53842_1252_1_12905 ι ec_h0 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12905 ι ec_h0 d)

private theorem ec53842_1252_1_13211 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_13149 ι ec_h0 d)) (ec53842_1252_1_13149 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_13149 ι ec_h0 d)

private theorem ec53842_1252_1_13223 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_1252_1_12788 ι ec_h0 d) (ec53842_1252_1_11892 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12788 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11892 s))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_1252_1_12788 ι ec_h0 d) (ec53842_1252_1_11892 s)

private theorem ec53842_1252_1_13262 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4977 (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_12925 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13308 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12414 k) ec53842_1252_1_3988) → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945) (ec53842_1252_1_12414 k) ec53842_1252_1_3988

private theorem ec53842_1252_1_13312 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_13264 ι ec_h0 d s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_13264 ι ec_h0 d s)

private theorem ec53842_1252_1_13333 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_874 (ec53842_1252_1_12705 ι ec_h0 d)) (ec53842_1252_1_12705 ι ec_h0 d) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_1252_1_874 (ec53842_1252_1_12705 ι ec_h0 d) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_452)

private theorem ec53842_1252_1_13614 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_4813 (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4993 (nat_lit 2) (ec53842_1252_1_11895 k) (ec53842_1252_1_13262 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13617 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4977 (nat_lit 1) (ec53842_1252_1_11895 k) (ec53842_1252_1_13262 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13625 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) d t :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

private theorem ec53842_1252_1_13630 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_634 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

private theorem ec53842_1252_1_13634 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_634 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

private theorem ec53842_1252_1_13636 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) ec53842_1252_1_634 (ec53842_1252_1_13492 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

private theorem ec53842_1252_1_13671 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13643 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13643 k)

private theorem ec53842_1252_1_13691 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13643 k)

private theorem ec53842_1252_1_13697 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13643 k)

private theorem ec53842_1252_1_13800 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

private theorem ec53842_1252_1_13813 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1034 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

private theorem ec53842_1252_1_13818 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) d t :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

private theorem ec53842_1252_1_13826 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1034 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

private theorem ec53842_1252_1_13831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_595 (ec53842_1252_1_12669 ι ec_h0 d) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (ec53842_1252_1_12227 ι ec_h0 d) (@instNonemptyOfInhabited (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited ι d)))

private theorem ec53842_1252_1_13836 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_13831 ι ec_h0 d).1

private theorem ec53842_1252_1_13845 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_13852 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_13861 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_13867 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_13874 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_14103 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12241 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12825 ι ec_h0 d) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12241 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12241 s) ec53842_1252_1_576 (ec53842_1252_1_12241 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12241 s))

private theorem ec53842_1252_1_14170 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4996 (ec53842_1252_1_12169 k) ec53842_1252_1_11637 (ec53842_1252_1_4993 (nat_lit 1) (ec53842_1252_1_12169 k) (ec53842_1252_1_13617 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14214 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1315 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_4053 (ec53842_1252_1_13836 ι ec_h0 d)

private theorem ec53842_1252_1_14238 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12313 k (ec53842_1252_1_12229 k (ec53842_1252_1_4996 (ec53842_1252_1_11895 k) ec53842_1252_1_11637 (ec53842_1252_1_13614 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_14340 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_12905 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 200) (ec53842_1252_1_12705 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12705 ι ec_h0 d) Bool.false (nat_lit 200) (nat_lit 0) (ec53842_1252_1_13333 ι ec_h0 d)

private theorem ec53842_1252_1_14514 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13149 ι ec_h0 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) (ec53842_1252_1_13149 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_12039 s) (ec53842_1252_1_13149 ι ec_h0 d) ec53842_1252_1_576 (ec53842_1252_1_13149 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_13149 ι ec_h0 d))

private theorem ec53842_1252_1_14517 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) ec53842_1252_1_576) (ec53842_1252_1_13149 ι ec_h0 d)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) (ec53842_1252_1_13149 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_12039 s) ec53842_1252_1_576 (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13211 ι ec_h0 d)

private theorem ec53842_1252_1_14741 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) ec53842_1252_1_557 (ec53842_1252_1_13252 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13625 k ec53842_1252_1_557 ec53842_1252_1_4813 (ec53842_1252_1_13252 k) (ec53842_1252_1_13636 k)

private theorem ec53842_1252_1_14774 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_14771 ι ec_h0 d s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) y) c :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_14771 ι ec_h0 d s)

private theorem ec53842_1252_1_14779 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_14771 ι ec_h0 d s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_14771 ι ec_h0 d s)

private theorem ec53842_1252_1_14789 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_14771 ι ec_h0 d s)

private theorem ec53842_1252_1_14807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_14789 ι ec_h0 d s ec53842_1252_1_576

private theorem ec53842_1252_1_14908 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_14899 ι ec_h0 d s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14899 ι ec_h0 d s) y) c :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_14899 ι ec_h0 d s)

private theorem ec53842_1252_1_14916 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12241 s) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) (ec53842_1252_1_12241 s)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_14789 ι ec_h0 d s (ec53842_1252_1_12241 s)

private theorem ec53842_1252_1_14942 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) ec53842_1252_1_718 (ec53842_1252_1_13504 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13818 k ec53842_1252_1_718 ec53842_1252_1_2813 (ec53842_1252_1_13504 k) (ec53842_1252_1_13800 k)

private theorem ec53842_1252_1_15016 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_14999 ι ec_h0 d s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14999 ι ec_h0 d s) y) c :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_14999 ι ec_h0 d s)

private theorem ec53842_1252_1_15059 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13149 ι ec_h0 d) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) (ec53842_1252_1_13149 ι ec_h0 d)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) c) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_14789 ι ec_h0 d s (ec53842_1252_1_13149 ι ec_h0 d)

private theorem ec53842_1252_1_15108 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_576) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_576

private theorem ec53842_1252_1_15151 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)

private theorem ec53842_1252_1_15153 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967104) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967104) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967104) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_412 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)

private theorem ec53842_1252_1_15156 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967104) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967104) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967104) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_412 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)

private theorem ec53842_1252_1_15165 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15159 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15159 ι ec_h0 d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15159 ι ec_h0 d s) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15159 ι ec_h0 d s)

private theorem ec53842_1252_1_15248 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) ec53842_1252_1_263 (ec53842_1252_1_12985 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13625 k ec53842_1252_1_263 ec53842_1252_1_576 (ec53842_1252_1_12985 k) (ec53842_1252_1_14741 k)

private theorem ec53842_1252_1_15275 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12039 s)) (ec53842_1252_1_13447 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12039 s) (ec53842_1252_1_13078 ι ec_h0 d) (ec53842_1252_1_12241 s) (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_12978 ι ec_h0 d) (ec53842_1252_1_12190 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_12825 ι ec_h0 d) ec53842_1252_1_576 (ec53842_1252_1_12241 s) (ec53842_1252_1_12241 s) (ec53842_1252_1_12460 s))

private theorem ec53842_1252_1_15307 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) ec53842_1252_1_455 (ec53842_1252_1_13272 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13818 k ec53842_1252_1_455 ec53842_1252_1_984 (ec53842_1252_1_13272 k) (ec53842_1252_1_14942 k)

private theorem ec53842_1252_1_15467 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) ec53842_1252_1_183 (ec53842_1252_1_12904 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13818 k ec53842_1252_1_183 ec53842_1252_1_576 (ec53842_1252_1_12904 k) (ec53842_1252_1_15307 k)

private theorem ec53842_1252_1_15469 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1034 ec53842_1252_1_183) :=
  fun (k : Nat) ↦ ec53842_1252_1_13813 k ec53842_1252_1_183 ec53842_1252_1_576 (ec53842_1252_1_12904 k) (ec53842_1252_1_15307 k)

private theorem ec53842_1252_1_15509 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_1050 (ec53842_1252_1_15506 ι ec_h0 d s)

private theorem ec53842_1252_1_15513 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_1112 (ec53842_1252_1_15506 ι ec_h0 d s)

private theorem ec53842_1252_1_15514 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_1173 (ec53842_1252_1_15506 ι ec_h0 d s)

private theorem ec53842_1252_1_15521 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_1096 (ec53842_1252_1_15506 ι ec_h0 d s)

private theorem ec53842_1252_1_15541 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_652 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)

private theorem ec53842_1252_1_15543 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_652 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)

private theorem ec53842_1252_1_15545 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)

private theorem ec53842_1252_1_15548 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)

private theorem ec53842_1252_1_15864 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) ec53842_1252_1_147 ec53842_1252_1_1713 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) ec53842_1252_1_147 (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_1713 (ec53842_1252_1_15151 ι ec_h0 d s)

private theorem ec53842_1252_1_15996 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_412 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15156 ι ec_h0 d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967104)) (ec53842_1252_1_15864 ι ec_h0 d s)

private theorem ec53842_1252_1_16035 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) (ec53842_1252_1_12039 s)) (ec53842_1252_1_14917 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_14774 ι ec_h0 d s (ec53842_1252_1_12039 s) (ec53842_1252_1_14820 ι ec_h0 d s) (ec53842_1252_1_12241 s) (ec53842_1252_1_14917 ι ec_h0 d s) (ec53842_1252_1_14779 ι ec_h0 d s) (ec53842_1252_1_12190 s) (ec53842_1252_1_14807 ι ec_h0 d s (ec53842_1252_1_12241 s) (ec53842_1252_1_12241 s) (ec53842_1252_1_12460 s))

private theorem ec53842_1252_1_16091 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_14771 ι ec_h0 d s) (ec53842_1252_1_12905 ι ec_h0 d)) (ec53842_1252_1_15042 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_14774 ι ec_h0 d s (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_14820 ι ec_h0 d s) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_15042 ι ec_h0 d s) (ec53842_1252_1_14779 ι ec_h0 d s) (ec53842_1252_1_13074 ι ec_h0 d) (ec53842_1252_1_14807 ι ec_h0 d s (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13211 ι ec_h0 d))

private theorem ec53842_1252_1_16150 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) ec53842_1252_1_464 (ec53842_1252_1_15104 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15514 ι ec_h0 d s ec53842_1252_1_464 (ec53842_1252_1_15103 ι ec_h0 d s) (ec53842_1252_1_15104 ι ec_h0 d s) (ec53842_1252_1_15513 ι ec_h0 d s)

private theorem ec53842_1252_1_16159 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) ec53842_1252_1_472 (ec53842_1252_1_15131 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15545 ι ec_h0 d s ec53842_1252_1_472 (ec53842_1252_1_15103 ι ec_h0 d s) (ec53842_1252_1_15131 ι ec_h0 d s) (ec53842_1252_1_15548 ι ec_h0 d s)

private theorem ec53842_1252_1_16268 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) ec53842_1252_1_69 ec53842_1252_1_1555 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15514 ι ec_h0 d s ec53842_1252_1_69 (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_1555 (ec53842_1252_1_16150 ι ec_h0 d s)

private theorem ec53842_1252_1_16269 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) (ec53842_1252_1_15084 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 ec53842_1252_1_69) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15521 ι ec_h0 d s ec53842_1252_1_69 (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_1555 (ec53842_1252_1_16150 ι ec_h0 d s)

private theorem ec53842_1252_1_16281 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) ec53842_1252_1_52 ec53842_1252_1_1567 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15545 ι ec_h0 d s ec53842_1252_1_52 (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_1567 (ec53842_1252_1_16159 ι ec_h0 d s)

private theorem ec53842_1252_1_16330 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13304 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13369 ι ec_h0 d s) (ec53842_1252_1_13304 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_13369 ι ec_h0 d s) (ec53842_1252_1_13318 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13369 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12039 s) (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13369 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12201 s (ec53842_1252_1_12825 ι ec_h0 d)) (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_12083 s (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12241 s) (ec53842_1252_1_13078 ι ec_h0 d) (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_12190 s) (ec53842_1252_1_12978 ι ec_h0 d) (ec53842_1252_1_14103 ι ec_h0 d s)) (ec53842_1252_1_15275 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_13369 ι ec_h0 d s)) (ec53842_1252_1_12838 ι ec_h0 d)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12039 s) (ec53842_1252_1_11912 s) (ec53842_1252_1_13369 ι ec_h0 d s) (ec53842_1252_1_13304 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_13066 ι ec_h0 d (ec53842_1252_1_12039 s)) (ec53842_1252_1_13369 ι ec_h0 d s) (ec53842_1252_1_13523 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12039 s) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_12241 s) (ec53842_1252_1_13523 ι ec_h0 d s) (ec53842_1252_1_13074 ι ec_h0 d) (ec53842_1252_1_12190 s) (ec53842_1252_1_14514 ι ec_h0 d s)) (ec53842_1252_1_12083 s (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12241 s) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13523 ι ec_h0 d s) (ec53842_1252_1_12190 s) (ec53842_1252_1_13074 ι ec_h0 d) (ec53842_1252_1_14517 ι ec_h0 d s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_13304 ι ec_h0 d s)) (ec53842_1252_1_11897 s))

private theorem ec53842_1252_1_16339 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_993 (ec53842_1252_1_12621 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) (Nat.add ec53842_1252_1_3615 ec53842_1252_1_3362) ec53842_1252_1_993 (ec53842_1252_1_12621 k) (Nat.mul (nat_lit 138203136) ec53842_1252_1_1495) (Nat.mul (nat_lit 25) ec53842_1252_1_1281) (ec53842_1252_1_13697 k ec53842_1252_1_576 ec53842_1252_1_1495 (nat_lit 138203136) (ec53842_1252_1_13634 k ec53842_1252_1_263 ec53842_1252_1_576 (ec53842_1252_1_12985 k) (ec53842_1252_1_14741 k))) (ec53842_1252_1_13691 k (ec53842_1252_1_12414 k) ec53842_1252_1_1281 (nat_lit 25) (ec53842_1252_1_13630 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744)) (ec53842_1252_1_15248 k))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13643 k) ec53842_1252_1_3615 ec53842_1252_1_3362 Bool.true Bool.true (ec53842_1252_1_13671 k ec53842_1252_1_993 ec53842_1252_1_5001 ec53842_1252_1_2036 ec53842_1252_1_2258 (ec53842_1252_1_13691 k ec53842_1252_1_576 ec53842_1252_1_1741 (nat_lit 138203136) (ec53842_1252_1_13630 k ec53842_1252_1_263 ec53842_1252_1_576 (ec53842_1252_1_12985 k) (ec53842_1252_1_14741 k))) (ec53842_1252_1_13697 k ec53842_1252_1_4813 ec53842_1252_1_2002 (nat_lit 25) (ec53842_1252_1_13634 k ec53842_1252_1_557 ec53842_1252_1_4813 (ec53842_1252_1_13252 k) (ec53842_1252_1_13636 k))) ec53842_1252_1_11711) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13643 k) ec53842_1252_1_2956 Bool.true (nat_lit 24) (ec53842_1252_1_13671 k ec53842_1252_1_4813 (ec53842_1252_1_12414 k) ec53842_1252_1_1847 ec53842_1252_1_1246 (ec53842_1252_1_13630 k ec53842_1252_1_557 ec53842_1252_1_4813 (ec53842_1252_1_13252 k) (ec53842_1252_1_13636 k)) (ec53842_1252_1_13634 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744)) (ec53842_1252_1_15248 k)) (ec53842_1252_1_4993 (nat_lit 0) (ec53842_1252_1_12414 k) (ec53842_1252_1_4977 (nat_lit 0) (ec53842_1252_1_12169 k) (ec53842_1252_1_13617 ι ec_h0 C c S k genericMarker))))))

private theorem ec53842_1252_1_16352 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_652 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15541 ι ec_h0 d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967112)) (ec53842_1252_1_16281 ι ec_h0 d s)

private theorem ec53842_1252_1_16481 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_15084 ι ec_h0 d s) (ec53842_1252_1_15094 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_14771 ι ec_h0 d s) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_15084 ι ec_h0 d s) (ec53842_1252_1_15094 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_14791 ι ec_h0 d s (ec53842_1252_1_13264 ι ec_h0 d s)) (ec53842_1252_1_15084 ι ec_h0 d s) (ec53842_1252_1_15109 ι ec_h0 d s) (ec53842_1252_1_14774 ι ec_h0 d s (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14820 ι ec_h0 d s) (ec53842_1252_1_13411 ι ec_h0 d s) (ec53842_1252_1_15109 ι ec_h0 d s) (ec53842_1252_1_14779 ι ec_h0 d s) (ec53842_1252_1_13312 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14820 ι ec_h0 d s) ec53842_1252_1_576 (ec53842_1252_1_14820 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_14820 ι ec_h0 d s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14771 ι ec_h0 d s) (ec53842_1252_1_13411 ι ec_h0 d s) (ec53842_1252_1_14820 ι ec_h0 d s) (ec53842_1252_1_15109 ι ec_h0 d s) (ec53842_1252_1_13312 ι ec_h0 d s) (ec53842_1252_1_14779 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_13264 ι ec_h0 d s) ec53842_1252_1_576 (ec53842_1252_1_14820 ι ec_h0 d s) (ec53842_1252_1_14820 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_14820 ι ec_h0 d s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_15094 ι ec_h0 d s)) (ec53842_1252_1_13223 ι ec_h0 d s)

private theorem ec53842_1252_1_16511 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_15094 ι ec_h0 d s) (ec53842_1252_1_15112 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_14899 ι ec_h0 d s) (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_15094 ι ec_h0 d s) (ec53842_1252_1_15112 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_14910 ι ec_h0 d s (ec53842_1252_1_12825 ι ec_h0 d)) (ec53842_1252_1_15094 ι ec_h0 d s) (ec53842_1252_1_15120 ι ec_h0 d s) (ec53842_1252_1_14908 ι ec_h0 d s (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_14917 ι ec_h0 d s) (ec53842_1252_1_13078 ι ec_h0 d) (ec53842_1252_1_15120 ι ec_h0 d s) (ec53842_1252_1_16035 ι ec_h0 d s) (ec53842_1252_1_12978 ι ec_h0 d) (ec53842_1252_1_14916 ι ec_h0 d s (ec53842_1252_1_13078 ι ec_h0 d) (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_14103 ι ec_h0 d s))) (ec53842_1252_1_14774 ι ec_h0 d s (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_14820 ι ec_h0 d s) (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_15120 ι ec_h0 d s) (ec53842_1252_1_14779 ι ec_h0 d s) (ec53842_1252_1_15275 ι ec_h0 d s) (ec53842_1252_1_14807 ι ec_h0 d s (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_13447 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_13447 ι ec_h0 d s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_15112 ι ec_h0 d s)) (ec53842_1252_1_12838 ι ec_h0 d)

private theorem ec53842_1252_1_16531 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_15112 ι ec_h0 d s) (ec53842_1252_1_15095 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_14999 ι ec_h0 d s) (ec53842_1252_1_12039 s) (ec53842_1252_1_11912 s) (ec53842_1252_1_15112 ι ec_h0 d s) (ec53842_1252_1_15095 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_15022 ι ec_h0 d s (ec53842_1252_1_12039 s)) (ec53842_1252_1_15112 ι ec_h0 d s) (ec53842_1252_1_15129 ι ec_h0 d s) (ec53842_1252_1_15016 ι ec_h0 d s (ec53842_1252_1_12039 s) (ec53842_1252_1_15042 ι ec_h0 d s) (ec53842_1252_1_12241 s) (ec53842_1252_1_15129 ι ec_h0 d s) (ec53842_1252_1_16091 ι ec_h0 d s) (ec53842_1252_1_12190 s) (ec53842_1252_1_15059 ι ec_h0 d s (ec53842_1252_1_12241 s) (ec53842_1252_1_13523 ι ec_h0 d s) (ec53842_1252_1_14514 ι ec_h0 d s))) (ec53842_1252_1_14908 ι ec_h0 d s (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_14917 ι ec_h0 d s) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_15129 ι ec_h0 d s) (ec53842_1252_1_16035 ι ec_h0 d s) (ec53842_1252_1_13074 ι ec_h0 d) (ec53842_1252_1_14916 ι ec_h0 d s (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13523 ι ec_h0 d s) (ec53842_1252_1_14517 ι ec_h0 d s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_15095 ι ec_h0 d s)) (ec53842_1252_1_11897 s)

private theorem ec53842_1252_1_16544 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_15095 ι ec_h0 d s) (ec53842_1252_1_15098 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_14881 ι ec_h0 d s) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12919 ι ec_h0 d) (ec53842_1252_1_15095 ι ec_h0 d s) (ec53842_1252_1_15098 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_14894 ι ec_h0 d s (ec53842_1252_1_12905 ι ec_h0 d)) (ec53842_1252_1_15095 ι ec_h0 d s) (ec53842_1252_1_15122 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_14881 ι ec_h0 d s) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_14907 ι ec_h0 d s) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_15122 ι ec_h0 d s) (ec53842_1252_1_14774 ι ec_h0 d s (ec53842_1252_1_11912 s) (ec53842_1252_1_14820 ι ec_h0 d s) (ec53842_1252_1_12096 s) (ec53842_1252_1_14907 ι ec_h0 d s) (ec53842_1252_1_14779 ι ec_h0 d s) (ec53842_1252_1_12040 s) (ec53842_1252_1_14807 ι ec_h0 d s (ec53842_1252_1_12096 s) (ec53842_1252_1_12096 s) (ec53842_1252_1_12274 s))) (ec53842_1252_1_13074 ι ec_h0 d) (ec53842_1252_1_14789 ι ec_h0 d s (ec53842_1252_1_12096 s) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13480 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12096 s) ec53842_1252_1_576 (ec53842_1252_1_12096 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12096 s))))) (ec53842_1252_1_15016 ι ec_h0 d s (ec53842_1252_1_11912 s) (ec53842_1252_1_15042 ι ec_h0 d s) (ec53842_1252_1_12096 s) (ec53842_1252_1_15122 ι ec_h0 d s) (ec53842_1252_1_16091 ι ec_h0 d s) (ec53842_1252_1_12040 s) (ec53842_1252_1_15059 ι ec_h0 d s (ec53842_1252_1_12096 s) (ec53842_1252_1_13480 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_12905 ι ec_h0 d) ec53842_1252_1_576 (ec53842_1252_1_12096 s) (ec53842_1252_1_12096 s) (ec53842_1252_1_12274 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53842_1252_1_14881 ι ec_h0 d s) (nat_lit 200) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_15070 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_15070 ι ec_h0 d s))) (ec53842_1252_1_14340 ι ec_h0 d)

private theorem ec53842_1252_1_16578 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12381 k (ec53842_1252_1_13308 k (ec53842_1252_1_12409 k (ec53842_1252_1_14170 ι ec_h0 C c S k genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) (Nat.add ec53842_1252_1_6070 ec53842_1252_1_5507) ec53842_1252_1_3988 (ec53842_1252_1_12414 k) (Nat.add ec53842_1252_1_2199 ec53842_1252_1_2643) (ec53842_1252_1_1351 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13797 k) ec53842_1252_1_984 ec53842_1252_1_3063 ec53842_1252_1_2199 ec53842_1252_1_2643 (ec53842_1252_1_13813 k ec53842_1252_1_455 ec53842_1252_1_984 (ec53842_1252_1_13272 k) (ec53842_1252_1_14942 k)) (ec53842_1252_1_13874 k ec53842_1252_1_2813 ec53842_1252_1_2499 (nat_lit 64) (ec53842_1252_1_13813 k ec53842_1252_1_718 ec53842_1252_1_2813 (ec53842_1252_1_13504 k) (ec53842_1252_1_13800 k)))) (ec53842_1252_1_13826 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440)) (ec53842_1252_1_15467 k)) (nat_lit 249) (@Eq.refl Bool Bool.true) (ec53842_1252_1_13852 k ec53842_1252_1_6070 ec53842_1252_1_5507 Bool.true Bool.true (ec53842_1252_1_13852 k ec53842_1252_1_2743 ec53842_1252_1_4500 Bool.false Bool.true (ec53842_1252_1_13861 k ec53842_1252_1_2441 Bool.false (nat_lit 249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13797 k) ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2128 (nat_lit 0) (ec53842_1252_1_13826 k ec53842_1252_1_455 ec53842_1252_1_984 (ec53842_1252_1_13272 k) (ec53842_1252_1_14942 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13797 k)) ec53842_1252_1_1829)) (ec53842_1252_1_13861 k ec53842_1252_1_4253 Bool.true (nat_lit 1599) (ec53842_1252_1_13845 k ec53842_1252_1_3043 ec53842_1252_1_917 ec53842_1252_1_2719 ec53842_1252_1_2197 (ec53842_1252_1_13867 k ec53842_1252_1_2813 ec53842_1252_1_2471 (nat_lit 10) (ec53842_1252_1_13826 k ec53842_1252_1_718 ec53842_1252_1_2813 (ec53842_1252_1_13504 k) (ec53842_1252_1_13800 k))) (ec53842_1252_1_13874 k ec53842_1252_1_576 ec53842_1252_1_1854 (nat_lit 7) (ec53842_1252_1_15469 k)) ec53842_1252_1_11549))) (ec53842_1252_1_13852 k ec53842_1252_1_3991 ec53842_1252_1_2562 Bool.true Bool.true (ec53842_1252_1_13861 k ec53842_1252_1_3640 Bool.true (nat_lit 9) (ec53842_1252_1_13845 k ec53842_1252_1_993 (ec53842_1252_1_12621 k) ec53842_1252_1_2179 ec53842_1252_1_2034 (ec53842_1252_1_13867 k ec53842_1252_1_576 ec53842_1252_1_1995 (nat_lit 138203136) (ec53842_1252_1_13826 k ec53842_1252_1_183 ec53842_1252_1_576 (ec53842_1252_1_12904 k) (ec53842_1252_1_15307 k))) (ec53842_1252_1_13874 k (ec53842_1252_1_12414 k) ec53842_1252_1_1581 (nat_lit 25) (ec53842_1252_1_13813 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440)) (ec53842_1252_1_15467 k))) (ec53842_1252_1_16339 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_13861 k ec53842_1252_1_2132 Bool.true (nat_lit 1382020159) (ec53842_1252_1_13845 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13797 k)) (ec53842_1252_1_15469 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19766 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_910 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_19793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967104) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967104) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967104) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_412 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15153 ι ec_h0 d s

private theorem ec53842_1252_1_19795 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15151 ι ec_h0 d s

private theorem ec53842_1252_1_19796 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_15112 ι ec_h0 d s) (ec53842_1252_1_15095 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_16531 ι ec_h0 d s

private theorem ec53842_1252_1_19801 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15513 ι ec_h0 d s

private theorem ec53842_1252_1_19802 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15521 ι ec_h0 d s

private theorem ec53842_1252_1_19807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15509 ι ec_h0 d s

private theorem ec53842_1252_1_19815 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_652 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15543 ι ec_h0 d s

private theorem ec53842_1252_1_19819 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_15084 ι ec_h0 d s) (ec53842_1252_1_15094 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_16481 ι ec_h0 d s

private theorem ec53842_1252_1_19820 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15548 ι ec_h0 d s

private theorem ec53842_1252_1_19821 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_652 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_16352 ι ec_h0 d s

private theorem ec53842_1252_1_19825 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_412 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15996 ι ec_h0 d s

private theorem ec53842_1252_1_19844 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) ec53842_1252_1_69 ec53842_1252_1_1555 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_16268 ι ec_h0 d s

private theorem ec53842_1252_1_19848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) (ec53842_1252_1_15084 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 ec53842_1252_1_69) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_16269 ι ec_h0 d s

private theorem ec53842_1252_1_19849 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_576) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15108 ι ec_h0 d s

private theorem ec53842_1252_1_19853 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) ec53842_1252_1_472 (ec53842_1252_1_15131 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_16159 ι ec_h0 d s

private theorem ec53842_1252_1_19856 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_652 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15541 ι ec_h0 d s

private theorem ec53842_1252_1_19866 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_15094 ι ec_h0 d s) (ec53842_1252_1_15112 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_16511 ι ec_h0 d s

private theorem ec53842_1252_1_19870 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15159 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15159 ι ec_h0 d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15159 ι ec_h0 d s) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_15165 ι ec_h0 d s

private theorem ec53842_1252_1_19877 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_15095 ι ec_h0 d s) (ec53842_1252_1_15098 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_16544 ι ec_h0 d s

private theorem ec53842_1252_1_19982 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_14238 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_20010 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_16578 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_20037 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19754 B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_1310 (ec53842_1252_1_19754 B) ec53842_1252_1_1795 (ec53842_1252_1_19766 B hB)

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20051 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_888 (ec53842_1252_1_19703 s B)) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_1252_1_888 (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_20125 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_742 (ec53842_1252_1_20113 s B)

private theorem ec53842_1252_1_20132 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_653 (ec53842_1252_1_20113 s B)

private theorem ec53842_1252_1_20140 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_776 (ec53842_1252_1_20113 s B)

private theorem ec53842_1252_1_20280 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)

private theorem ec53842_1252_1_20281 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_787 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)

private theorem ec53842_1252_1_20286 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_787 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)

private theorem ec53842_1252_1_20289 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)

private theorem ec53842_1252_1_20300 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_671 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)

private theorem ec53842_1252_1_20302 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)

private theorem ec53842_1252_1_20304 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)

private theorem ec53842_1252_1_20308 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_671 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)

private theorem ec53842_1252_1_20311 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20287 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20287 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20287 s B)

private theorem ec53842_1252_1_20319 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_20337 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20297 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20297 s B)

private theorem ec53842_1252_1_20338 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20297 s B)

private theorem ec53842_1252_1_20372 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) ec53842_1252_1_576 ec53842_1252_1_1038 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1038) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_20297 s B) ec53842_1252_1_576 ec53842_1252_1_1038

private theorem ec53842_1252_1_20375 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_19775 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec53842_1252_1_19703 s B))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 0) (ec53842_1252_1_20051 s B)

private theorem ec53842_1252_1_20384 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)

private theorem ec53842_1252_1_20385 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)

private theorem ec53842_1252_1_20388 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1225 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)

private theorem ec53842_1252_1_20391 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1225 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)

private theorem ec53842_1252_1_20403 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20383 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20383 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20383 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20383 s B)

private theorem ec53842_1252_1_20460 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4412 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20462 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20465 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4412 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20469 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20477 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20478 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20480 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20481 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20484 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20486 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20487 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20488 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20494 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20495 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20512 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) ec53842_1252_1_576 ec53842_1252_1_4567 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_4567) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20494 ι ec_h0 k d s B ec53842_1252_1_576 ec53842_1252_1_4567

private theorem ec53842_1252_1_20544 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) ec53842_1252_1_62 (ec53842_1252_1_19892 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_850 (ec53842_1252_1_20113 s B) ec53842_1252_1_62 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19892 s B) (ec53842_1252_1_20132 s B)

private theorem ec53842_1252_1_20605 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) ec53842_1252_1_428 (ec53842_1252_1_19927 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20289 s B ec53842_1252_1_428 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19927 s B) (ec53842_1252_1_20280 s B)

private theorem ec53842_1252_1_20623 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) ec53842_1252_1_348 (ec53842_1252_1_19937 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20304 s B ec53842_1252_1_348 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19937 s B) (ec53842_1252_1_20302 s B)

private theorem ec53842_1252_1_20695 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) ec53842_1252_1_705 (ec53842_1252_1_20207 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20384 s B ec53842_1252_1_705 (ec53842_1252_1_19754 B) (ec53842_1252_1_20207 s B) (ec53842_1252_1_20385 s B)

private theorem ec53842_1252_1_20724 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) ec53842_1252_1_108 ec53842_1252_1_1754 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20289 s B ec53842_1252_1_108 (ec53842_1252_1_19703 s B) ec53842_1252_1_1754 (ec53842_1252_1_20605 s B)

private theorem ec53842_1252_1_20760 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) ec53842_1252_1_10 ec53842_1252_1_1787 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20304 s B ec53842_1252_1_10 (ec53842_1252_1_19703 s B) ec53842_1252_1_1787 (ec53842_1252_1_20623 s B)

private theorem ec53842_1252_1_20795 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_4285 (ec53842_1252_1_20334 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_4285 (ec53842_1252_1_19754 B) (ec53842_1252_1_20334 ι ec_h0 k d s B) (ec53842_1252_1_20469 ι ec_h0 k d s B)

private theorem ec53842_1252_1_20883 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_671 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20300 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12237074405596107417229885440004)) (ec53842_1252_1_20760 s B)

private theorem ec53842_1252_1_20901 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) ec53842_1252_1_517 (ec53842_1252_1_20030 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20384 s B ec53842_1252_1_517 (ec53842_1252_1_12272 s) (ec53842_1252_1_20030 s B) (ec53842_1252_1_20695 s B)

private theorem ec53842_1252_1_21037 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_4117 (ec53842_1252_1_20212 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_4117 (ec53842_1252_1_12272 s) (ec53842_1252_1_20212 ι ec_h0 k d s B) (ec53842_1252_1_20795 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21073 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) ec53842_1252_1_275 ec53842_1252_1_1494 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20384 s B ec53842_1252_1_275 (ec53842_1252_1_19811 s B) ec53842_1252_1_1494 (ec53842_1252_1_20901 s B)

private theorem ec53842_1252_1_21261 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_3879 (ec53842_1252_1_19897 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_3879 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19897 ι ec_h0 k d s) (ec53842_1252_1_21037 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21277 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21278 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21279 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6800 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21280 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21282 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21283 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21285 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21286 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21287 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21288 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21290 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21291 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21293 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21294 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21296 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_2813 ec53842_1252_1_7299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_7299) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21283 ι ec_h0 k d s B ec53842_1252_1_2813 ec53842_1252_1_7299

private theorem ec53842_1252_1_21298 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_576 ec53842_1252_1_6978 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_6978) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21283 ι ec_h0 k d s B ec53842_1252_1_576 ec53842_1252_1_6978

private theorem ec53842_1252_1_21341 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_3671 (ec53842_1252_1_19889 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_3671 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_19889 ι ec_h0 k d s) (ec53842_1252_1_21261 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21356 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_3454 (ec53842_1252_1_19896 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_3454 (ec53842_1252_1_19852 ι ec_h0 d s) (ec53842_1252_1_19896 ι ec_h0 k d s) (ec53842_1252_1_21341 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21370 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_3211 (ec53842_1252_1_19917 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_3211 (ec53842_1252_1_12169 k) (ec53842_1252_1_19917 ι ec_h0 k d s) (ec53842_1252_1_21356 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21387 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2995 (ec53842_1252_1_19865 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_2995 (ec53842_1252_1_11895 k) (ec53842_1252_1_19865 ι ec_h0 d s) (ec53842_1252_1_21370 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21426 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19775 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_845 (ec53842_1252_1_20113 s B) ec53842_1252_1_3984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19775 s B) (nat_lit 0) ec53842_1252_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_20131 s B)) (ec53842_1252_1_20140 s B ec53842_1252_1_62 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19892 s B) (ec53842_1252_1_20132 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20131 s B) ec53842_1252_1_1800 ec53842_1252_1_2653 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_20131 s B) ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20131 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19703 s B) (nat_lit 0) ec53842_1252_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_20131 s B)) (ec53842_1252_1_20125 s B (nat_lit 1) (ec53842_1252_1_19703 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_20544 s B)) (ec53842_1252_1_20044 s B hB))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_20131 s B) (ec53842_1252_1_19828 s B) (ec53842_1252_1_19775 s B) ec53842_1252_1_1025 ec53842_1252_1_1018 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20131 s B) (ec53842_1252_1_19703 s B) ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_20140 s B (nat_lit 1) (ec53842_1252_1_19703 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_20544 s B))) (ec53842_1252_1_20125 s B ec53842_1252_1_62 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19892 s B) (ec53842_1252_1_20132 s B)) (ec53842_1252_1_20375 s B)))

private theorem ec53842_1252_1_21427 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2881 (ec53842_1252_1_19845 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_2881 (ec53842_1252_1_19874 ι ec_h0 d s) (ec53842_1252_1_19845 ι ec_h0 d s) (ec53842_1252_1_21387 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21436 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)) (ec53842_1252_1_19808 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4412 ec53842_1252_1_2609) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20460 ι ec_h0 k d s B ec53842_1252_1_2609 (ec53842_1252_1_19808 ι ec_h0 d s) (ec53842_1252_1_19864 ι ec_h0 d s) (ec53842_1252_1_21427 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21437 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2609 (ec53842_1252_1_19864 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_2609 (ec53842_1252_1_19808 ι ec_h0 d s) (ec53842_1252_1_19864 ι ec_h0 d s) (ec53842_1252_1_21427 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21444 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2457 (ec53842_1252_1_19830 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_2457 (ec53842_1252_1_11878 s) (ec53842_1252_1_19830 ι ec_h0 d s) (ec53842_1252_1_21437 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21452 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2142 (ec53842_1252_1_19799 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_2142 (ec53842_1252_1_12175 s) (ec53842_1252_1_19799 ι ec_h0 d s) (ec53842_1252_1_21444 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21455 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2101 (ec53842_1252_1_19863 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_2101 (ec53842_1252_1_19798 ι ec_h0 d s) (ec53842_1252_1_19863 ι ec_h0 d s) (ec53842_1252_1_21452 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21460 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6666 (ec53842_1252_1_21268 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6666 (ec53842_1252_1_12121 s) (ec53842_1252_1_21268 ι ec_h0 k d s B) (ec53842_1252_1_21280 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21461 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_1383 (ec53842_1252_1_19826 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_1383 (ec53842_1252_1_19855 ι ec_h0 d s) (ec53842_1252_1_19826 ι ec_h0 d s) (ec53842_1252_1_21455 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21467 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_1075 (ec53842_1252_1_19859 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_1075 ec53842_1252_1_2813 (ec53842_1252_1_19859 ι ec_h0 d s) (ec53842_1252_1_21461 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21476 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_643 (ec53842_1252_1_12398 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_643 (ec53842_1252_1_19869 ι ec_h0 d s) (ec53842_1252_1_12398 s) (ec53842_1252_1_21467 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21480 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_465 ec53842_1252_1_3147 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_465 (ec53842_1252_1_11923 s) ec53842_1252_1_3147 (ec53842_1252_1_21476 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21484 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_200 ec53842_1252_1_1735 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20462 ι ec_h0 k d s B ec53842_1252_1_200 ec53842_1252_1_984 ec53842_1252_1_1735 (ec53842_1252_1_21480 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21492 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4412 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20460 ι ec_h0 k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529434379904500)) (ec53842_1252_1_21484 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21497 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_4567) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20512 ι ec_h0 k d s B (nat_lit 1048576) (ec53842_1252_1_21492 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21519 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6624 (ec53842_1252_1_21262 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6624 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_21262 ι ec_h0 k d s B) (ec53842_1252_1_21460 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21563 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6502 (ec53842_1252_1_21245 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6502 (ec53842_1252_1_19834 ι ec_h0 d s) (ec53842_1252_1_21245 ι ec_h0 k d s B) (ec53842_1252_1_21519 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21600 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6365 (ec53842_1252_1_21217 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6365 (ec53842_1252_1_11878 s) (ec53842_1252_1_21217 ι ec_h0 k d s B) (ec53842_1252_1_21563 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21637 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6213 (ec53842_1252_1_21177 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6213 (ec53842_1252_1_12175 s) (ec53842_1252_1_21177 ι ec_h0 k d s B) (ec53842_1252_1_21600 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21687 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6101 (ec53842_1252_1_21155 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6101 (ec53842_1252_1_11923 s) (ec53842_1252_1_21155 ι ec_h0 k d s B) (ec53842_1252_1_21637 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21720 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5898 (ec53842_1252_1_21111 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5898 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_21111 ι ec_h0 k d s B) (ec53842_1252_1_21687 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21746 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5812 (ec53842_1252_1_21057 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5812 (ec53842_1252_1_19880 s B) (ec53842_1252_1_21057 ι ec_h0 k d s B) (ec53842_1252_1_21720 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21771 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5642 (ec53842_1252_1_20988 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5642 (ec53842_1252_1_19818 ι ec_h0 d s) (ec53842_1252_1_20988 ι ec_h0 k d s B) (ec53842_1252_1_21746 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5488 (ec53842_1252_1_20965 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5488 (ec53842_1252_1_19846 ι ec_h0 d s) (ec53842_1252_1_20965 ι ec_h0 k d s B) (ec53842_1252_1_21771 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21818 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5425 (ec53842_1252_1_20911 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5425 (ec53842_1252_1_19823 ι ec_h0 d s) (ec53842_1252_1_20911 ι ec_h0 k d s B) (ec53842_1252_1_21793 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21839 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5229 (ec53842_1252_1_20900 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5229 ec53842_1252_1_328 (ec53842_1252_1_20900 ι ec_h0 k d s B) (ec53842_1252_1_21818 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21861 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5113 (ec53842_1252_1_20877 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5113 (ec53842_1252_1_19754 B) (ec53842_1252_1_20877 ι ec_h0 k d s B) (ec53842_1252_1_21839 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21880 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4986 (ec53842_1252_1_20869 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4986 ec53842_1252_1_331 (ec53842_1252_1_20869 ι ec_h0 k d s B) (ec53842_1252_1_21861 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21903 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6800 ec53842_1252_1_4746) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_4746 ec53842_1252_1_327 (ec53842_1252_1_20834 ι ec_h0 k d s B) (ec53842_1252_1_21880 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21904 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4746 (ec53842_1252_1_20834 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4746 ec53842_1252_1_327 (ec53842_1252_1_20834 ι ec_h0 k d s B) (ec53842_1252_1_21880 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21920 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4615 (ec53842_1252_1_20803 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4615 (ec53842_1252_1_12272 s) (ec53842_1252_1_20803 ι ec_h0 k d s B) (ec53842_1252_1_21904 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21934 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4452 (ec53842_1252_1_20754 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4452 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20754 ι ec_h0 k d s B) (ec53842_1252_1_21920 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21944 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4182 (ec53842_1252_1_20729 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4182 ec53842_1252_1_326 (ec53842_1252_1_20729 ι ec_h0 k d s B) (ec53842_1252_1_21934 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21958 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4059 (ec53842_1252_1_20684 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4059 (ec53842_1252_1_19868 ι ec_h0 d s) (ec53842_1252_1_20684 ι ec_h0 k d s B) (ec53842_1252_1_21944 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21966 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3809 (ec53842_1252_1_20641 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3809 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_20641 ι ec_h0 k d s B) (ec53842_1252_1_21958 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21973 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3632 (ec53842_1252_1_20599 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3632 (ec53842_1252_1_19852 ι ec_h0 d s) (ec53842_1252_1_20599 ι ec_h0 k d s B) (ec53842_1252_1_21966 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21980 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3532 (ec53842_1252_1_20568 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3532 (ec53842_1252_1_19703 s B) (ec53842_1252_1_20568 ι ec_h0 k d s B) (ec53842_1252_1_21973 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21987 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3352 (ec53842_1252_1_20503 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3352 (ec53842_1252_1_19876 ι ec_h0 d s) (ec53842_1252_1_20503 ι ec_h0 k d s B) (ec53842_1252_1_21980 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21994 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3058 (ec53842_1252_1_20418 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3058 (ec53842_1252_1_12169 k) (ec53842_1252_1_20418 ι ec_h0 k d s B) (ec53842_1252_1_21987 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21998 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2869 (ec53842_1252_1_20359 ι ec_h0 d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2869 (ec53842_1252_1_11895 k) (ec53842_1252_1_20359 ι ec_h0 d s B) (ec53842_1252_1_21994 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22002 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2676 (ec53842_1252_1_20121 ι ec_h0 d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2676 (ec53842_1252_1_19874 ι ec_h0 d s) (ec53842_1252_1_20121 ι ec_h0 d s B) (ec53842_1252_1_21998 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22007 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2435 (ec53842_1252_1_19806 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2435 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19806 ι ec_h0 d s) (ec53842_1252_1_22002 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22009 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2210 (ec53842_1252_1_19858 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2210 (ec53842_1252_1_19774 ι ec_h0 d) (ec53842_1252_1_19858 ι ec_h0 d s) (ec53842_1252_1_22007 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22011 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (ec53842_1252_1_19808 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 ec53842_1252_1_1921) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_1921 (ec53842_1252_1_19808 ι ec_h0 d s) (ec53842_1252_1_19809 ι ec_h0 d s) (ec53842_1252_1_22009 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22012 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1921 (ec53842_1252_1_19809 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1921 (ec53842_1252_1_19808 ι ec_h0 d s) (ec53842_1252_1_19809 ι ec_h0 d s) (ec53842_1252_1_22009 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22015 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1387 (ec53842_1252_1_19841 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1387 (ec53842_1252_1_19798 ι ec_h0 d s) (ec53842_1252_1_19841 ι ec_h0 d s) (ec53842_1252_1_22012 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22016 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1004 (ec53842_1252_1_19838 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1004 (ec53842_1252_1_19855 ι ec_h0 d s) (ec53842_1252_1_19838 ι ec_h0 d s) (ec53842_1252_1_22015 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22018 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_655 (ec53842_1252_1_19816 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_655 ec53842_1252_1_2813 (ec53842_1252_1_19816 ι ec_h0 d s) (ec53842_1252_1_22016 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22019 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 ec53842_1252_1_655) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_655 ec53842_1252_1_2813 (ec53842_1252_1_19816 ι ec_h0 d s) (ec53842_1252_1_22016 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22021 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_508 ec53842_1252_1_3158 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_508 (ec53842_1252_1_19869 ι ec_h0 d s) ec53842_1252_1_3158 (ec53842_1252_1_22018 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22022 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_35 ec53842_1252_1_1772 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_35 ec53842_1252_1_984 ec53842_1252_1_1772 (ec53842_1252_1_22021 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22024 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21277 ι ec_h0 k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529441223911200)) (ec53842_1252_1_22022 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22377 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19823 ι ec_h0 d s) ec53842_1252_1_2947) (Nat.add ec53842_1252_1_8818 ec53842_1252_1_7372) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21290 ι ec_h0 k d s B (ec53842_1252_1_19823 ι ec_h0 d s) ec53842_1252_1_2947 ec53842_1252_1_8818 ec53842_1252_1_7372 (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_5425 (ec53842_1252_1_19823 ι ec_h0 d s) (ec53842_1252_1_20911 ι ec_h0 k d s B) (ec53842_1252_1_21793 ι ec_h0 k d s B)) (ec53842_1252_1_21296 ι ec_h0 k d s B (nat_lit 1) (ec53842_1252_1_22019 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22403 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10537 ec53842_1252_1_10652) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10537 ec53842_1252_1_10652 Bool.false Bool.false (ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10517 Bool.false (nat_lit 91750399) (ec53842_1252_1_21286 ι ec_h0 k d s B (ec53842_1252_1_11923 s) (ec53842_1252_1_12272 s) ec53842_1252_1_9035 ec53842_1252_1_8533 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_6101 (ec53842_1252_1_11923 s) (ec53842_1252_1_21155 ι ec_h0 k d s B) (ec53842_1252_1_21637 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_4615 (ec53842_1252_1_12272 s) (ec53842_1252_1_20803 ι ec_h0 k d s B) (ec53842_1252_1_21904 ι ec_h0 k d s B)) (ec53842_1252_1_12053 s))) (ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10632 Bool.false (nat_lit 91750399) (ec53842_1252_1_21287 ι ec_h0 k d s B (ec53842_1252_1_19846 ι ec_h0 d s) (ec53842_1252_1_19834 ι ec_h0 d s) ec53842_1252_1_8886 ec53842_1252_1_9157 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_5488 (ec53842_1252_1_19846 ι ec_h0 d s) (ec53842_1252_1_20965 ι ec_h0 k d s B) (ec53842_1252_1_21771 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_6502 (ec53842_1252_1_19834 ι ec_h0 d s) (ec53842_1252_1_21245 ι ec_h0 k d s B) (ec53842_1252_1_21519 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_19840 ι ec_h0 d s) (ec53842_1252_1_19873 ι ec_h0 d s) (ec53842_1252_1_13223 ι ec_h0 d s))))

private theorem ec53842_1252_1_22496 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real ec53842_1252_1_327 ec53842_1252_1_2813 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8580 ec53842_1252_1_7299) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21287 ι ec_h0 k d s B ec53842_1252_1_327 ec53842_1252_1_2813 ec53842_1252_1_8580 ec53842_1252_1_7299 (ec53842_1252_1_21903 ι ec_h0 k d s B) (ec53842_1252_1_22019 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22497 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8580 ec53842_1252_1_7299) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22496 ι ec_h0 k d s B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53842_1252_1_22515 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 183500799)) ec53842_1252_1_10046) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10046 Bool.false (nat_lit 183500799) (ec53842_1252_1_22497 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22593 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19775 s B) (ec53842_1252_1_19828 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8189 ec53842_1252_1_7751) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21286 ι ec_h0 k d s B (ec53842_1252_1_19828 s B) (ec53842_1252_1_19775 s B) ec53842_1252_1_8189 ec53842_1252_1_7751 (ec53842_1252_1_21293 ι ec_h0 k d s B (ec53842_1252_1_19703 s B) ec53842_1252_1_8122 (nat_lit 2) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_3532 (ec53842_1252_1_19703 s B) (ec53842_1252_1_20568 ι ec_h0 k d s B) (ec53842_1252_1_21973 ι ec_h0 k d s B))) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_2435 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19806 ι ec_h0 d s) (ec53842_1252_1_22002 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22594 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8189 ec53842_1252_1_7751) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22593 ι ec_h0 k d s B (ec53842_1252_1_20375 s B)

private theorem ec53842_1252_1_22604 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19774 ι ec_h0 d) (ec53842_1252_1_13062 ι ec_h0 d ec53842_1252_1_326) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7626 ec53842_1252_1_10544) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21287 ι ec_h0 k d s B (ec53842_1252_1_19774 ι ec_h0 d) (ec53842_1252_1_13062 ι ec_h0 d ec53842_1252_1_326) ec53842_1252_1_7626 ec53842_1252_1_10544 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_2210 (ec53842_1252_1_19774 ι ec_h0 d) (ec53842_1252_1_19858 ι ec_h0 d s) (ec53842_1252_1_22007 ι ec_h0 k d s B)) (ec53842_1252_1_21290 ι ec_h0 k d s B (ec53842_1252_1_19788 ι ec_h0 d) ec53842_1252_1_326 ec53842_1252_1_9192 ec53842_1252_1_8411 (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_6624 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_21262 ι ec_h0 k d s B) (ec53842_1252_1_21460 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_4182 ec53842_1252_1_326 (ec53842_1252_1_20729 ι ec_h0 k d s B) (ec53842_1252_1_21934 ι ec_h0 k d s B)))

private theorem ec53842_1252_1_22606 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7626 ec53842_1252_1_10544) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22604 ι ec_h0 k d s B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_19782 ι ec_h0 d) Bool.false (nat_lit 200) (nat_lit 1) (ec53842_1252_1_13333 ι ec_h0 d) (@Eq.refl Bool Bool.true)).1 (ec53842_1252_1_14214 ι ec_h0 d))

private theorem ec53842_1252_1_22607 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_10021) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10021 Bool.false (nat_lit 24) (ec53842_1252_1_22594 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22623 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 91750399)) ec53842_1252_1_10958) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10958 Bool.false (nat_lit 91750399) (ec53842_1252_1_22606 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22626 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (Nat.add (Nat.add ec53842_1252_1_11684 ec53842_1252_1_11694) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 128) ec53842_1252_1_7584) (ec53842_1252_1_6873 ec53842_1252_1_3532))))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (Nat.add ec53842_1252_1_11684 ec53842_1252_1_11694) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec53842_1252_1_19808 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11684 ec53842_1252_1_11694) (ec53842_1252_1_19703 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec53842_1252_1_19808 ι ec_h0 d s)) (ec53842_1252_1_6873 ec53842_1252_1_3532) (Nat.mul (nat_lit 128) ec53842_1252_1_7584) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_3532 (ec53842_1252_1_19703 s B) (ec53842_1252_1_20568 ι ec_h0 k d s B) (ec53842_1252_1_21973 ι ec_h0 k d s B)) (ec53842_1252_1_21293 ι ec_h0 k d s B (ec53842_1252_1_19808 ι ec_h0 d s) ec53842_1252_1_7584 (nat_lit 128) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_1921 (ec53842_1252_1_19808 ι ec_h0 d s) (ec53842_1252_1_19809 ι ec_h0 d s) (ec53842_1252_1_22009 ι ec_h0 k d s B)))

private theorem ec53842_1252_1_22627 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_10691 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10059 ec53842_1252_1_10691) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10059 ec53842_1252_1_10691 Bool.false Bool.false (ec53842_1252_1_22607 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22628 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (Nat.add (Nat.add ec53842_1252_1_11684 ec53842_1252_1_11694) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (Nat.mul (nat_lit 128) ec53842_1252_1_7584) (ec53842_1252_1_6873 ec53842_1252_1_3532))))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (Nat.add ec53842_1252_1_11684 ec53842_1252_1_11694) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec53842_1252_1_19808 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22626 ι ec_h0 k d s B (nat_lit 49)

private theorem ec53842_1252_1_22629 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (Nat.add ec53842_1252_1_11684 ec53842_1252_1_11694) s_1 → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec53842_1252_1_19808 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22628 ι ec_h0 k d s B (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_22630 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (Nat.add ec53842_1252_1_11684 ec53842_1252_1_11694) Bool.true → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec53842_1252_1_19808 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22629 ι ec_h0 k d s B Bool.true

private theorem ec53842_1252_1_22637 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_10625 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10968 ec53842_1252_1_10625) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10968 ec53842_1252_1_10625 Bool.false Bool.true (ec53842_1252_1_22623 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22646 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19775 s B) (ec53842_1252_1_19874 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7773 ec53842_1252_1_7854) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21285 ι ec_h0 k d s B (ec53842_1252_1_19775 s B) (ec53842_1252_1_19874 ι ec_h0 d s) ec53842_1252_1_7773 ec53842_1252_1_7854 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_2435 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19806 ι ec_h0 d s) (ec53842_1252_1_22002 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_2676 (ec53842_1252_1_19874 ι ec_h0 d s) (ec53842_1252_1_20121 ι ec_h0 d s B) (ec53842_1252_1_21998 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22651 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19852 ι ec_h0 d s) (ec53842_1252_1_19869 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8224 ec53842_1252_1_7167) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21287 ι ec_h0 k d s B (ec53842_1252_1_19852 ι ec_h0 d s) (ec53842_1252_1_19869 ι ec_h0 d s) ec53842_1252_1_8224 ec53842_1252_1_7167 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_3632 (ec53842_1252_1_19852 ι ec_h0 d s) (ec53842_1252_1_20599 ι ec_h0 k d s B) (ec53842_1252_1_21966 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_508 (ec53842_1252_1_19869 ι ec_h0 d s) ec53842_1252_1_3158 (ec53842_1252_1_22018 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22652 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8224 ec53842_1252_1_7167) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22651 ι ec_h0 k d s B (ec53842_1252_1_19819 ι ec_h0 d s)

private theorem ec53842_1252_1_22661 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_19836 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19823 ι ec_h0 d s) ec53842_1252_1_2947) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_9008 ec53842_1252_1_10170) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21291 ι ec_h0 k d s B (ec53842_1252_1_19836 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19823 ι ec_h0 d s) ec53842_1252_1_2947) ec53842_1252_1_9008 ec53842_1252_1_10170 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_5898 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_21111 ι ec_h0 k d s B) (ec53842_1252_1_21687 ι ec_h0 k d s B)) (ec53842_1252_1_22377 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22667 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_9870) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_9870 Bool.false (nat_lit 24) (ec53842_1252_1_22652 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22682 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real ec53842_1252_1_326 ec53842_1252_1_1683 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8430 ec53842_1252_1_10423) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21287 ι ec_h0 k d s B ec53842_1252_1_326 ec53842_1252_1_1683 ec53842_1252_1_8430 ec53842_1252_1_10423 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_4182 ec53842_1252_1_326 (ec53842_1252_1_20729 ι ec_h0 k d s B) (ec53842_1252_1_21934 ι ec_h0 k d s B)) (ec53842_1252_1_21290 ι ec_h0 k d s B ec53842_1252_1_572 ec53842_1252_1_331 ec53842_1252_1_8620 ec53842_1252_1_8658 (ec53842_1252_1_21283 ι ec_h0 k d s B ec53842_1252_1_327 ec53842_1252_1_8596 (nat_lit 3) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_4746 ec53842_1252_1_327 (ec53842_1252_1_20834 ι ec_h0 k d s B) (ec53842_1252_1_21880 ι ec_h0 k d s B))) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_4986 ec53842_1252_1_331 (ec53842_1252_1_20869 ι ec_h0 k d s B) (ec53842_1252_1_21861 ι ec_h0 k d s B)))

private theorem ec53842_1252_1_22683 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8430 ec53842_1252_1_10423) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22682 ι ec_h0 k d s B ec53842_1252_1_1819

private theorem ec53842_1252_1_22684 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19852 ι ec_h0 d s) ec53842_1252_1_576) (Nat.add ec53842_1252_1_8201 ec53842_1252_1_6978) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21290 ι ec_h0 k d s B (ec53842_1252_1_19852 ι ec_h0 d s) ec53842_1252_1_576 ec53842_1252_1_8201 ec53842_1252_1_6978 (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_3632 (ec53842_1252_1_19852 ι ec_h0 d s) (ec53842_1252_1_20599 ι ec_h0 k d s B) (ec53842_1252_1_21966 ι ec_h0 k d s B)) (ec53842_1252_1_22024 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22698 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 91750399)) ec53842_1252_1_10970) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10970 Bool.false (nat_lit 91750399) (ec53842_1252_1_22683 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22708 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_10079 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10985 ec53842_1252_1_10079) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10985 ec53842_1252_1_10079 Bool.false Bool.false (ec53842_1252_1_22698 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22731 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7096 ec53842_1252_1_7995) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21285 ι ec_h0 k d s B ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_7096 ec53842_1252_1_7995 (ec53842_1252_1_21293 ι ec_h0 k d s B ec53842_1252_1_576 ec53842_1252_1_6890 (nat_lit 18446744073709551616) (ec53842_1252_1_21279 ι ec_h0 k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529441223911200)) (ec53842_1252_1_22022 ι ec_h0 k d s B))) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_3058 (ec53842_1252_1_12169 k) (ec53842_1252_1_20418 ι ec_h0 k d s B) (ec53842_1252_1_21987 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22732 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7096 ec53842_1252_1_7995) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_22731 ι ec_h0 k d s B (ec53842_1252_1_20010 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22735 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19798 ι ec_h0 d s) (ec53842_1252_1_19842 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7468 ec53842_1252_1_7672) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21287 ι ec_h0 k d s B (ec53842_1252_1_19798 ι ec_h0 d s) (ec53842_1252_1_19842 ι ec_h0 d s) ec53842_1252_1_7468 ec53842_1252_1_7672 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_1387 (ec53842_1252_1_19798 ι ec_h0 d s) (ec53842_1252_1_19841 ι ec_h0 d s) (ec53842_1252_1_22012 ι ec_h0 k d s B)) (ec53842_1252_1_21283 ι ec_h0 k d s B (ec53842_1252_1_19808 ι ec_h0 d s) ec53842_1252_1_7532 (nat_lit 200) (ec53842_1252_1_22011 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22736 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7468 ec53842_1252_1_7672) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22735 ι ec_h0 k d s B (ec53842_1252_1_19877 ι ec_h0 d s)

private theorem ec53842_1252_1_22745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 11821949021847551999999)) ec53842_1252_1_9760) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_9760 Bool.true (nat_lit 11821949021847551999999) (ec53842_1252_1_22732 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22748 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_9757) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_9757 Bool.false (nat_lit 24) (ec53842_1252_1_22736 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22749 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19855 ι ec_h0 d s) (ec53842_1252_1_19798 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7411 ec53842_1252_1_7489) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21287 ι ec_h0 k d s B (ec53842_1252_1_19855 ι ec_h0 d s) (ec53842_1252_1_19798 ι ec_h0 d s) ec53842_1252_1_7411 ec53842_1252_1_7489 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_1004 (ec53842_1252_1_19855 ι ec_h0 d s) (ec53842_1252_1_19838 ι ec_h0 d s) (ec53842_1252_1_22015 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_1387 (ec53842_1252_1_19798 ι ec_h0 d s) (ec53842_1252_1_19841 ι ec_h0 d s) (ec53842_1252_1_22012 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22750 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7411 ec53842_1252_1_7489) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22749 ι ec_h0 k d s B (ec53842_1252_1_19796 ι ec_h0 d s)

private theorem ec53842_1252_1_22753 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_10961 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_9793 ec53842_1252_1_10961) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_9793 ec53842_1252_1_10961 Bool.true Bool.false (ec53842_1252_1_22745 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22761 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_9626) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_9626 Bool.false (nat_lit 24) (ec53842_1252_1_22750 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22770 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_9795 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_9695 ec53842_1252_1_9795) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_9695 ec53842_1252_1_9795 Bool.false Bool.false (ec53842_1252_1_22761 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22785 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19869 ι ec_h0 d s) (ec53842_1252_1_19855 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7175 ec53842_1252_1_7396) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21287 ι ec_h0 k d s B (ec53842_1252_1_19869 ι ec_h0 d s) (ec53842_1252_1_19855 ι ec_h0 d s) ec53842_1252_1_7175 ec53842_1252_1_7396 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_508 (ec53842_1252_1_19869 ι ec_h0 d s) ec53842_1252_1_3158 (ec53842_1252_1_22018 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_1004 (ec53842_1252_1_19855 ι ec_h0 d s) (ec53842_1252_1_19838 ι ec_h0 d s) (ec53842_1252_1_22015 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22786 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7175 ec53842_1252_1_7396) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22785 ι ec_h0 k d s B (ec53842_1252_1_19866 ι ec_h0 d s)

private theorem ec53842_1252_1_22795 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_9532) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_9532 Bool.false (nat_lit 24) (ec53842_1252_1_22786 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22811 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_10477 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_9582 ec53842_1252_1_10477) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_9582 ec53842_1252_1_10477 Bool.false Bool.false (ec53842_1252_1_22795 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22832 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_3016 ec53842_1252_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7355 ec53842_1252_1_7047) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21285 ι ec_h0 k d s B ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_7355 ec53842_1252_1_7047 (ec53842_1252_1_21293 ι ec_h0 k d s B ec53842_1252_1_2813 ec53842_1252_1_7248 (nat_lit 100) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_655 ec53842_1252_1_2813 (ec53842_1252_1_19816 ι ec_h0 d s) (ec53842_1252_1_22016 ι ec_h0 k d s B))) (ec53842_1252_1_21298 ι ec_h0 k d s B (nat_lit 70) (ec53842_1252_1_22024 ι ec_h0 k d s B))

private theorem ec53842_1252_1_22833 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7355 ec53842_1252_1_7047) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22832 ι ec_h0 k d s B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_1252_1_22843 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 7017471)) ec53842_1252_1_9493) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_9493 Bool.true (nat_lit 7017471) (ec53842_1252_1_22833 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22895 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10715 ec53842_1252_1_9914) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10715 ec53842_1252_1_9914 Bool.false Bool.false (ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10701 Bool.false (nat_lit 6012954214399) (ec53842_1252_1_21286 ι ec_h0 k d s B (ec53842_1252_1_12117 s) (ec53842_1252_1_12175 s) ec53842_1252_1_9168 ec53842_1252_1_9098 (ec53842_1252_1_21293 ι ec_h0 k d s B (ec53842_1252_1_11878 s) ec53842_1252_1_9127 (nat_lit 30000) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_6365 (ec53842_1252_1_11878 s) (ec53842_1252_1_21217 ι ec_h0 k d s B) (ec53842_1252_1_21563 ι ec_h0 k d s B))) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_6213 (ec53842_1252_1_12175 s) (ec53842_1252_1_21177 ι ec_h0 k d s B) (ec53842_1252_1_21600 ι ec_h0 k d s B)) (ec53842_1252_1_12574 s))) (ec53842_1252_1_22667 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22904 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11125 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11205 ec53842_1252_1_11125) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_11205 ec53842_1252_1_11125 Bool.false Bool.false (ec53842_1252_1_22895 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23079 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19874 ι ec_h0 d s) (ec53842_1252_1_19794 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7845 ec53842_1252_1_9816) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21287 ι ec_h0 k d s B (ec53842_1252_1_19874 ι ec_h0 d s) (ec53842_1252_1_19794 ι ec_h0 d s) ec53842_1252_1_7845 ec53842_1252_1_9816 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_2676 (ec53842_1252_1_19874 ι ec_h0 d s) (ec53842_1252_1_20121 ι ec_h0 d s B) (ec53842_1252_1_21998 ι ec_h0 k d s B)) (ec53842_1252_1_22684 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23080 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7845 ec53842_1252_1_9816) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_23079 ι ec_h0 k d s B (ec53842_1252_1_19849 ι ec_h0 d s)

private theorem ec53842_1252_1_23088 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_1252_1_10675) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10675 Bool.false (nat_lit 24) (ec53842_1252_1_23080 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23149 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_9582 ec53842_1252_1_10477) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22811 ι ec_h0 k d s B (ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10454 Bool.false (nat_lit 91750399) (ec53842_1252_1_21287 ι ec_h0 k d s B (ec53842_1252_1_19834 ι ec_h0 d s) (ec53842_1252_1_19876 ι ec_h0 d s) ec53842_1252_1_9159 ec53842_1252_1_8090 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_6502 (ec53842_1252_1_19834 ι ec_h0 d s) (ec53842_1252_1_21245 ι ec_h0 k d s B) (ec53842_1252_1_21519 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_3352 (ec53842_1252_1_19876 ι ec_h0 d s) (ec53842_1252_1_20503 ι ec_h0 k d s B) (ec53842_1252_1_21980 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_19873 ι ec_h0 d s) (ec53842_1252_1_13304 ι ec_h0 d s) (ec53842_1252_1_16330 ι ec_h0 d s))))

private theorem ec53842_1252_1_23174 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_7330 ec53842_1252_1_9545) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_7330 ec53842_1252_1_9545 Bool.false Bool.true (ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_7163 Bool.false (nat_lit 91750399) (ec53842_1252_1_21286 ι ec_h0 k d s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 (nat_lit 0) ec53842_1252_1_7056 (ec53842_1252_1_21288 ι ec_h0 k d s B) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_35 ec53842_1252_1_984 ec53842_1252_1_1772 (ec53842_1252_1_22021 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))) (ec53842_1252_1_22843 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23209 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10985 ec53842_1252_1_10079) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22708 ι ec_h0 k d s B (ec53842_1252_1_22515 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23262 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_9695 ec53842_1252_1_9795) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22770 ι ec_h0 k d s B (ec53842_1252_1_22748 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23263 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10987 ec53842_1252_1_11304) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10987 ec53842_1252_1_11304 Bool.false Bool.false (ec53842_1252_1_23262 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23325 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10059 ec53842_1252_1_10691) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22627 ι ec_h0 k d s B (ec53842_1252_1_23088 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23329 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11265 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11218 ec53842_1252_1_11265) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_11218 ec53842_1252_1_11265 Bool.false Bool.false (ec53842_1252_1_23325 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23367 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11205 ec53842_1252_1_11125) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_22904 ι ec_h0 k d s B (ec53842_1252_1_23149 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23368 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11495 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11489 ec53842_1252_1_11495) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_11489 ec53842_1252_1_11495 Bool.false Bool.false (ec53842_1252_1_23367 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23392 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11218 ec53842_1252_1_11265) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_23329 ι ec_h0 k d s B (ec53842_1252_1_22403 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23433 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10987 ec53842_1252_1_11304) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_23263 ι ec_h0 k d s B (ec53842_1252_1_23209 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23523 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11489 ec53842_1252_1_11495) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_23368 ι ec_h0 k d s B (ec53842_1252_1_23433 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23725 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) ec53842_1252_1_108 ec53842_1252_1_1754 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20724 s B

private theorem ec53842_1252_1_23726 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) ec53842_1252_1_576 ec53842_1252_1_1038 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_1038) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20372 s B

private theorem ec53842_1252_1_23727 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_787 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20286 s B

private theorem ec53842_1252_1_23730 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20287 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20287 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20311 s B

private theorem ec53842_1252_1_23732 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_671 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20883 s B

private theorem ec53842_1252_1_23733 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_671 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20308 s B

private theorem ec53842_1252_1_23735 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12237074405596107417229885440004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12237074405596107417229885440004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12237074405596107417229885440004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_671 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20300 s B

private theorem ec53842_1252_1_23736 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) ec53842_1252_1_705 (ec53842_1252_1_20207 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20695 s B

private theorem ec53842_1252_1_23737 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) ec53842_1252_1_517 (ec53842_1252_1_20030 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20901 s B

private theorem ec53842_1252_1_23739 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20302 s B

private theorem ec53842_1252_1_23741 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20383 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20383 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20383 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20403 s B

private theorem ec53842_1252_1_23742 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20385 s B

private theorem ec53842_1252_1_23743 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1225 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20388 s B

private theorem ec53842_1252_1_23744 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20338 s B

private theorem ec53842_1252_1_23745 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967116) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967116) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967116) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_787 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20281 s B

private theorem ec53842_1252_1_23746 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) ec53842_1252_1_348 (ec53842_1252_1_19937 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20623 s B

private theorem ec53842_1252_1_23747 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20280 s B

private theorem ec53842_1252_1_23748 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20297 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20297 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20337 s B

private theorem ec53842_1252_1_23750 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) ec53842_1252_1_275 ec53842_1252_1_1494 :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_21073 s B

private theorem ec53842_1252_1_23751 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 186722937097108572650602508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 186722937097108572650602508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 186722937097108572650602508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1225 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20391 s B

private theorem ec53842_1252_1_23754 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) ec53842_1252_1_428 (ec53842_1252_1_19927 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_20605 s B

private theorem ec53842_1252_1_23755 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19775 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21426 s B hB

private theorem ec53842_1252_1_23757 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20319 s B hB

private theorem ec53842_1252_1_23758 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20044 s B hB

private theorem ec53842_1252_1_23761 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) ec53842_1252_1_69 ec53842_1252_1_1555 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19844 ι ec_h0 d s

private theorem ec53842_1252_1_23763 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19820 ι ec_h0 d s

private theorem ec53842_1252_1_23770 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15159 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15159 ι ec_h0 d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15159 ι ec_h0 d s) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19870 ι ec_h0 d s

private theorem ec53842_1252_1_23772 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) ec53842_1252_1_472 (ec53842_1252_1_15131 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19853 ι ec_h0 d s

private theorem ec53842_1252_1_23773 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_652 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19821 ι ec_h0 d s

private theorem ec53842_1252_1_23774 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19802 ι ec_h0 d s

private theorem ec53842_1252_1_23777 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19801 ι ec_h0 d s

private theorem ec53842_1252_1_23779 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19795 ι ec_h0 d s

private theorem ec53842_1252_1_23780 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_652 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19815 ι ec_h0 d s

private theorem ec53842_1252_1_23785 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) (ec53842_1252_1_15084 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 ec53842_1252_1_69) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19848 ι ec_h0 d s

private theorem ec53842_1252_1_23786 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967104) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967104) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967104) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_412 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19793 ι ec_h0 d s

private theorem ec53842_1252_1_23788 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_412 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19825 ι ec_h0 d s

private theorem ec53842_1252_1_23789 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24474148811192214834459761967112) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24474148811192214834459761967112) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24474148811192214834459761967112) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_652 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19856 ι ec_h0 d s

private theorem ec53842_1252_1_23791 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_15084 ι ec_h0 d s) ec53842_1252_1_576) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19849 ι ec_h0 d s

private theorem ec53842_1252_1_23793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_15506 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_19807 ι ec_h0 d s

private theorem ec53842_1252_1_23801 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4412 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20460 ι ec_h0 k d s B

private theorem ec53842_1252_1_23802 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_4285 (ec53842_1252_1_20334 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20795 ι ec_h0 k d s B

private theorem ec53842_1252_1_23803 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4412 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21492 ι ec_h0 k d s B

private theorem ec53842_1252_1_23804 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_643 (ec53842_1252_1_12398 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21476 ι ec_h0 k d s B

private theorem ec53842_1252_1_23805 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20484 ι ec_h0 k d s B

private theorem ec53842_1252_1_23806 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B

private theorem ec53842_1252_1_23807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2609 (ec53842_1252_1_19864 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21437 ι ec_h0 k d s B

private theorem ec53842_1252_1_23808 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_4117 (ec53842_1252_1_20212 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21037 ι ec_h0 k d s B

private theorem ec53842_1252_1_23809 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_1075 (ec53842_1252_1_19859 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21467 ι ec_h0 k d s B

private theorem ec53842_1252_1_23810 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20494 ι ec_h0 k d s B

private theorem ec53842_1252_1_23811 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_1383 (ec53842_1252_1_19826 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21461 ι ec_h0 k d s B

private theorem ec53842_1252_1_23812 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20488 ι ec_h0 k d s B

private theorem ec53842_1252_1_23813 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20487 ι ec_h0 k d s B

private theorem ec53842_1252_1_23814 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_3879 (ec53842_1252_1_19897 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21261 ι ec_h0 k d s B

private theorem ec53842_1252_1_23815 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20477 ι ec_h0 k d s B

private theorem ec53842_1252_1_23816 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_3454 (ec53842_1252_1_19896 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21356 ι ec_h0 k d s B

private theorem ec53842_1252_1_23817 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20478 ι ec_h0 k d s B

private theorem ec53842_1252_1_23818 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20495 ι ec_h0 k d s B

private theorem ec53842_1252_1_23819 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2457 (ec53842_1252_1_19830 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21444 ι ec_h0 k d s B

private theorem ec53842_1252_1_23820 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_3671 (ec53842_1252_1_19889 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21341 ι ec_h0 k d s B

private theorem ec53842_1252_1_23821 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21285 ι ec_h0 k d s B

private theorem ec53842_1252_1_23822 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B

private theorem ec53842_1252_1_23823 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529434379904500) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529434379904500) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529434379904500) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4412 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20465 ι ec_h0 k d s B

private theorem ec53842_1252_1_23824 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20469 ι ec_h0 k d s B

private theorem ec53842_1252_1_23825 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_4567) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21497 ι ec_h0 k d s B

private theorem ec53842_1252_1_23826 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_465 ec53842_1252_1_3147 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21480 ι ec_h0 k d s B

private theorem ec53842_1252_1_23827 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20481 ι ec_h0 k d s B

private theorem ec53842_1252_1_23828 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B)) (ec53842_1252_1_19808 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4412 ec53842_1252_1_2609) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21436 ι ec_h0 k d s B

private theorem ec53842_1252_1_23829 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2995 (ec53842_1252_1_19865 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21387 ι ec_h0 k d s B

private theorem ec53842_1252_1_23830 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_3211 (ec53842_1252_1_19917 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21370 ι ec_h0 k d s B

private theorem ec53842_1252_1_23831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20480 ι ec_h0 k d s B

private theorem ec53842_1252_1_23832 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20470 ι ec_h0 k d s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20470 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_20486 ι ec_h0 k d s B

private theorem ec53842_1252_1_23833 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2142 (ec53842_1252_1_19799 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21452 ι ec_h0 k d s B

private theorem ec53842_1252_1_23835 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) ec53842_1252_1_2101 (ec53842_1252_1_19863 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21455 ι ec_h0 k d s B

private theorem ec53842_1252_1_23838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_20010 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_23859 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real), Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) → @LT.lt Real Real.instLT (ec53842_1252_1_23753 s B) (ec53842_1252_1_23790 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real) (h : Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23753 s B) h

private theorem ec53842_1252_1_23860 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_23753 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_23790 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_1252_1_23753 s B) (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23859 ι ec_h0 d s B h) (ec53842_1252_1_23755 s B hB)

private theorem ec53842_1252_1_23861 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23790 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23753 s B) (ec53842_1252_1_23790 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23753 s B) (ec53842_1252_1_23755 s B hB)) (ec53842_1252_1_23859 ι ec_h0 d s B h)

private theorem ec53842_1252_1_23862_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_23790 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec53842_1252_1_23769 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B))) ↦ ec53842_1252_1_588 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23769 ι ec_h0 d s) (ec53842_1252_1_23861 ι ec_h0 d s B hB h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 872305872233851041640412622529434379904500) ec53842_1252_1_4412 (ec53842_1252_1_20412 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_11502 ec53842_1252_1_11590) (ec53842_1252_1_23790 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec53842_1252_1_23769 ι ec_h0 d s)) (ec53842_1252_1_4498 ec53842_1252_1_2881) (Nat.mul (nat_lit 256) ec53842_1252_1_5924) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_2881 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23760 ι ec_h0 d s) (ec53842_1252_1_23829 ι ec_h0 k d s B)) (ec53842_1252_1_23817 ι ec_h0 k d s B (ec53842_1252_1_23769 ι ec_h0 d s) ec53842_1252_1_5924 (nat_lit 256) (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_2609 (ec53842_1252_1_23769 ι ec_h0 d s) (ec53842_1252_1_19864 ι ec_h0 d s) (ec53842_1252_1_21427 ι ec_h0 k d s B))) (nat_lit 24) (@Eq.refl Bool Bool.true) Bool.true
    (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_11502 ec53842_1252_1_11590 Bool.true Bool.true (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_11019 ec53842_1252_1_11313 Bool.true Bool.false (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_9203 ec53842_1252_1_10279 Bool.true Bool.false (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_7947 ec53842_1252_1_5031 Bool.true Bool.true (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_7816 Bool.true (nat_lit 6422527) (ec53842_1252_1_23827 ι ec_h0 k d s B ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_5427 ec53842_1252_1_4788 (ec53842_1252_1_23817 ι ec_h0 k d s B ec53842_1252_1_2813 ec53842_1252_1_5251 (nat_lit 100) (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_1075 ec53842_1252_1_2813 (ec53842_1252_1_23771 ι ec_h0 d s) (ec53842_1252_1_23811 ι ec_h0 k d s B))) (ec53842_1252_1_20512 ι ec_h0 k d s B (nat_lit 70) (ec53842_1252_1_23803 ι ec_h0 k d s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_4806 Bool.true (nat_lit 218076468058462760209129661381474014986214) (ec53842_1252_1_23827 ι ec_h0 k d s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_4567 (ec53842_1252_1_23805 ι ec_h0 k d s B) (ec53842_1252_1_23803 ι ec_h0 k d s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_5174 ec53842_1252_1_9692 Bool.false Bool.false
    (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_4949 Bool.false (nat_lit 91750399) (ec53842_1252_1_23813 ι ec_h0 k d s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 (nat_lit 0) ec53842_1252_1_4811 (ec53842_1252_1_23805 ι ec_h0 k d s B) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_200 ec53842_1252_1_984 ec53842_1252_1_1735 (ec53842_1252_1_23826 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))) (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_9629 Bool.false (nat_lit 24) (ec53842_1252_1_23815 ι ec_h0 k d s B (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23765 ι ec_h0 d s) ec53842_1252_1_6120 ec53842_1252_1_8353 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_2881 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23760 ι ec_h0 d s) (ec53842_1252_1_23829 ι ec_h0 k d s B)) (ec53842_1252_1_23818 ι ec_h0 k d s B (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_576 ec53842_1252_1_6525 ec53842_1252_1_4567 (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_3454 (ec53842_1252_1_23764 ι ec_h0 d s) (ec53842_1252_1_23797 ι ec_h0 k d s) (ec53842_1252_1_23820 ι ec_h0 k d s B)) (ec53842_1252_1_23803 ι ec_h0 k d s B)) (ec53842_1252_1_23791 ι ec_h0 d s))))) (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_10439 ec53842_1252_1_10901 Bool.false Bool.false (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_8719 ec53842_1252_1_8605 Bool.false Bool.false (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_8621 Bool.false
    (nat_lit 91750399) (ec53842_1252_1_23813 ι ec_h0 k d s B (ec53842_1252_1_11923 s) (ec53842_1252_1_12272 s) ec53842_1252_1_5002 ec53842_1252_1_6773 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_465 (ec53842_1252_1_11923 s) ec53842_1252_1_3147 (ec53842_1252_1_23804 ι ec_h0 k d s B)) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_4117 (ec53842_1252_1_12272 s) (ec53842_1252_1_23834 ι ec_h0 k d s B) (ec53842_1252_1_23802 ι ec_h0 k d s B)) (ec53842_1252_1_12053 s))) (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_8531 Bool.false (nat_lit 6012954214399) (ec53842_1252_1_23813 ι ec_h0 k d s B (ec53842_1252_1_12117 s) (ec53842_1252_1_12175 s) ec53842_1252_1_6003 ec53842_1252_1_5713 (ec53842_1252_1_23817 ι ec_h0 k d s B (ec53842_1252_1_11878 s) ec53842_1252_1_5787 (nat_lit 30000) (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_2457 (ec53842_1252_1_11878 s) (ec53842_1252_1_23778 ι ec_h0 d s) (ec53842_1252_1_23807 ι ec_h0 k d s B))) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_2142 (ec53842_1252_1_12175 s) (ec53842_1252_1_23776 ι ec_h0 d s) (ec53842_1252_1_23819 ι ec_h0 k d s B)) (ec53842_1252_1_12574 s)))) (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_8604 ec53842_1252_1_10155 Bool.false Bool.false (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_8526 Bool.false (nat_lit 24) (ec53842_1252_1_23815 ι ec_h0 k d s B (ec53842_1252_1_23764 ι ec_h0 d s) (ec53842_1252_1_23759 ι ec_h0 d s) ec53842_1252_1_6463 ec53842_1252_1_5073 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_3454
    (ec53842_1252_1_23764 ι ec_h0 d s) (ec53842_1252_1_23797 ι ec_h0 k d s) (ec53842_1252_1_23820 ι ec_h0 k d s B)) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_643 (ec53842_1252_1_23759 ι ec_h0 d s) (ec53842_1252_1_12398 s) (ec53842_1252_1_23809 ι ec_h0 k d s B)) (ec53842_1252_1_19819 ι ec_h0 d s))) (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_8117 ec53842_1252_1_8304 Bool.false Bool.false (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_7979 Bool.false (nat_lit 24) (ec53842_1252_1_23815 ι ec_h0 k d s B (ec53842_1252_1_23759 ι ec_h0 d s) (ec53842_1252_1_23784 ι ec_h0 d s) ec53842_1252_1_5139 ec53842_1252_1_5357 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_643 (ec53842_1252_1_23759 ι ec_h0 d s) (ec53842_1252_1_12398 s) (ec53842_1252_1_23809 ι ec_h0 k d s B)) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_1383 (ec53842_1252_1_23784 ι ec_h0 d s) (ec53842_1252_1_23782 ι ec_h0 d s) (ec53842_1252_1_23835 ι ec_h0 k d s B)) (ec53842_1252_1_19866 ι ec_h0 d s))) (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_8193 Bool.false (nat_lit 24) (ec53842_1252_1_23815 ι ec_h0 k d s B (ec53842_1252_1_23784 ι ec_h0 d s) (ec53842_1252_1_23767 ι ec_h0 d s) ec53842_1252_1_5379 ec53842_1252_1_5552 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_1383 (ec53842_1252_1_23784 ι ec_h0 d s) (ec53842_1252_1_23782 ι ec_h0 d s) (ec53842_1252_1_23835 ι ec_h0 k d s B)) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_2101 (ec53842_1252_1_23767 ι ec_h0 d s) (ec53842_1252_1_23762 ι ec_h0 d s)
    (ec53842_1252_1_23833 ι ec_h0 k d s B)) (ec53842_1252_1_19796 ι ec_h0 d s))))))) (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_11253 ec53842_1252_1_11491 Bool.true Bool.true (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_10437 ec53842_1252_1_10660 Bool.false Bool.true (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_8606 ec53842_1252_1_8745 Bool.false Bool.false (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_8523 Bool.false (nat_lit 24) (ec53842_1252_1_23815 ι ec_h0 k d s B (ec53842_1252_1_23767 ι ec_h0 d s) (ec53842_1252_1_19842 ι ec_h0 d s) ec53842_1252_1_5505 ec53842_1252_1_6087 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_2101 (ec53842_1252_1_23767 ι ec_h0 d s) (ec53842_1252_1_23762 ι ec_h0 d s) (ec53842_1252_1_23833 ι ec_h0 k d s B)) (ec53842_1252_1_23810 ι ec_h0 k d s B (ec53842_1252_1_23769 ι ec_h0 d s) ec53842_1252_1_5939 (nat_lit 200) (ec53842_1252_1_23828 ι ec_h0 k d s B)) (ec53842_1252_1_19877 ι ec_h0 d s))) (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_8623 Bool.false (nat_lit 91750399) (ec53842_1252_1_23832 ι ec_h0 k d s B ec53842_1252_1_984 (ec53842_1252_1_19754 B) ec53842_1252_1_4718 ec53842_1252_1_6911 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_200 ec53842_1252_1_984 ec53842_1252_1_1735 (ec53842_1252_1_23826 ι ec_h0 k d s B)) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_4285 (ec53842_1252_1_19754 B) (ec53842_1252_1_23836 ι ec_h0 k d s B) (ec53842_1252_1_23824 ι ec_h0 k d s B)) (ec53842_1252_1_19766 B hB))))
    (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_9298 ec53842_1252_1_8791 Bool.true Bool.false (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_9233 Bool.true (nat_lit 91750399) (ec53842_1252_1_23827 ι ec_h0 k d s B (ec53842_1252_1_12383 s) (ec53842_1252_1_12172 s) ec53842_1252_1_5846 ec53842_1252_1_7593 (ec53842_1252_1_23817 ι ec_h0 k d s B (ec53842_1252_1_12175 s) ec53842_1252_1_5650 (nat_lit 65536) (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_2142 (ec53842_1252_1_12175 s) (ec53842_1252_1_23776 ι ec_h0 d s) (ec53842_1252_1_23819 ι ec_h0 k d s B))) (ec53842_1252_1_23818 ι ec_h0 k d s B (ec53842_1252_1_11923 s) ec53842_1252_1_965 ec53842_1252_1_4910 ec53842_1252_1_4828 (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_465 (ec53842_1252_1_11923 s) ec53842_1252_1_3147 (ec53842_1252_1_23804 ι ec_h0 k d s B)) (ec53842_1252_1_23825 ι ec_h0 k d s B)) (ec53842_1252_1_12997 s))) (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_8707 Bool.false (nat_lit 180388626431999999) (ec53842_1252_1_23832 ι ec_h0 k d s B (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_6279 ec53842_1252_1_5780 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_2995 (ec53842_1252_1_11895 k) (ec53842_1252_1_23794 ι ec_h0 d s) (ec53842_1252_1_23830 ι ec_h0 k d s B)) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_2457 (ec53842_1252_1_11878 s) (ec53842_1252_1_23778 ι ec_h0 d s) (ec53842_1252_1_23807 ι ec_h0 k d s B)) (ec53842_1252_1_20120_s841 ι ec_h0 C c S k genericMarker d s hs)))))
    (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_11108 ec53842_1252_1_11224 Bool.true Bool.true (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_9763 ec53842_1252_1_10298 Bool.true Bool.false (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_9714 Bool.true (nat_lit 180388626431999999) (ec53842_1252_1_23827 ι ec_h0 k d s B (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_6458 ec53842_1252_1_8286 (ec53842_1252_1_23817 ι ec_h0 k d s B (ec53842_1252_1_12169 k) ec53842_1252_1_6346 (nat_lit 65536) (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_3211 (ec53842_1252_1_12169 k) (ec53842_1252_1_23800 ι ec_h0 k d s) (ec53842_1252_1_23816 ι ec_h0 k d s B))) (ec53842_1252_1_23818 ι ec_h0 k d s B (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_6193 ec53842_1252_1_4828 (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_2995 (ec53842_1252_1_11895 k) (ec53842_1252_1_23794 ι ec_h0 d s) (ec53842_1252_1_23830 ι ec_h0 k d s B)) (ec53842_1252_1_23825 ι ec_h0 k d s B)) (ec53842_1252_1_19982 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_10276 Bool.false (nat_lit 91750399) (ec53842_1252_1_23813 ι ec_h0 k d s B (ec53842_1252_1_23723 s B) (ec53842_1252_1_23740 s B) ec53842_1252_1_9320 ec53842_1252_1_6741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_20470 ι ec_h0 k d s B) (ec53842_1252_1_12272 s) (ec53842_1252_1_19754 B) ec53842_1252_1_6858 ec53842_1252_1_6966 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_4117
    (ec53842_1252_1_12272 s) (ec53842_1252_1_23834 ι ec_h0 k d s B) (ec53842_1252_1_23802 ι ec_h0 k d s B)) (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_4285 (ec53842_1252_1_19754 B) (ec53842_1252_1_23836 ι ec_h0 k d s B) (ec53842_1252_1_23824 ι ec_h0 k d s B))) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_3879 (ec53842_1252_1_23740 s B) (ec53842_1252_1_23799 ι ec_h0 k d s) (ec53842_1252_1_23808 ι ec_h0 k d s B)) (ec53842_1252_1_23757 s B hB)))) (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_9772 ec53842_1252_1_10830 Bool.true Bool.true (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_9710 Bool.true (nat_lit 1399) (ec53842_1252_1_23827 ι ec_h0 k d s B (ec53842_1252_1_19871 ι ec_h0 d s) (ec53842_1252_1_19878 ι ec_h0 d s) ec53842_1252_1_6673 ec53842_1252_1_8167 (ec53842_1252_1_23817 ι ec_h0 k d s B (ec53842_1252_1_23768 ι ec_h0 d s) ec53842_1252_1_6598 (nat_lit 65536) (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_3671 (ec53842_1252_1_23768 ι ec_h0 d s) (ec53842_1252_1_23798 ι ec_h0 k d s) (ec53842_1252_1_23814 ι ec_h0 k d s B))) (ec53842_1252_1_23818 ι ec_h0 k d s B (ec53842_1252_1_23769 ι ec_h0 d s) ec53842_1252_1_965 ec53842_1252_1_5939 ec53842_1252_1_4828 (ec53842_1252_1_23828 ι ec_h0 k d s B) (ec53842_1252_1_23825 ι ec_h0 k d s B)) (ec53842_1252_1_20098_s841 ι ec_h0 C c S k genericMarker d s hs))) (ec53842_1252_1_23831 ι ec_h0 k d s B ec53842_1252_1_8460 ec53842_1252_1_10003 Bool.true Bool.false (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_8359 Bool.true
    (nat_lit 11821949021847551999999) (ec53842_1252_1_23827 ι ec_h0 k d s B ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_4791 ec53842_1252_1_6307 (ec53842_1252_1_23817 ι ec_h0 k d s B ec53842_1252_1_576 ec53842_1252_1_4532 (nat_lit 18446744073709551616) (ec53842_1252_1_23823 ι ec_h0 k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529434379904500)) (ec53842_1252_1_21484 ι ec_h0 k d s B))) (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_3211 (ec53842_1252_1_12169 k) (ec53842_1252_1_23800 ι ec_h0 k d s) (ec53842_1252_1_23816 ι ec_h0 k d s B)) (ec53842_1252_1_23838 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_23812 ι ec_h0 k d s B ec53842_1252_1_9974 Bool.false (nat_lit 91750399) (ec53842_1252_1_23832 ι ec_h0 k d s B (ec53842_1252_1_23740 s B) (ec53842_1252_1_15110 ι ec_h0 d s ec53842_1252_1_3014) ec53842_1252_1_6752 ec53842_1252_1_8689 (ec53842_1252_1_23823 ι ec_h0 k d s B ec53842_1252_1_3879 (ec53842_1252_1_23740 s B) (ec53842_1252_1_23799 ι ec_h0 k d s) (ec53842_1252_1_23808 ι ec_h0 k d s B)) (ec53842_1252_1_23818 ι ec_h0 k d s B (ec53842_1252_1_23768 ι ec_h0 d s) ec53842_1252_1_3014 ec53842_1252_1_6565 ec53842_1252_1_5445 (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_3671 (ec53842_1252_1_23768 ι ec_h0 d s) (ec53842_1252_1_23798 ι ec_h0 k d s) (ec53842_1252_1_23814 ι ec_h0 k d s B)) (ec53842_1252_1_23810 ι ec_h0 k d s B ec53842_1252_1_2813 ec53842_1252_1_5294 (nat_lit 7)
    (ec53842_1252_1_23801 ι ec_h0 k d s B ec53842_1252_1_1075 ec53842_1252_1_2813 (ec53842_1252_1_23771 ι ec_h0 d s) (ec53842_1252_1_23811 ι ec_h0 k d s B)))) (ec53842_1252_1_368 (nat_lit 7) (ec53842_1252_1_23731 s B) (ec53842_1252_1_23769 ι ec_h0 d s) (ec53842_1252_1_23758 s B hB) (ec53842_1252_1_22630 ι ec_h0 k d s B (ec53842_1252_1_23806 ι ec_h0 k d s B ec53842_1252_1_11684 ec53842_1252_1_11694 Bool.true Bool.true (ec53842_1252_1_23806 ι ec_h0 k d s B ec53842_1252_1_11606 ec53842_1252_1_11629 Bool.true Bool.false (ec53842_1252_1_23806 ι ec_h0 k d s B ec53842_1252_1_11261 ec53842_1252_1_11516 Bool.true Bool.false (ec53842_1252_1_23806 ι ec_h0 k d s B ec53842_1252_1_10638 ec53842_1252_1_10503 Bool.true Bool.true (ec53842_1252_1_23806 ι ec_h0 k d s B ec53842_1252_1_9945 ec53842_1252_1_7238 Bool.true Bool.true (ec53842_1252_1_23822 ι ec_h0 k d s B ec53842_1252_1_9905 Bool.true (nat_lit 24) (ec53842_1252_1_22646 ι ec_h0 k d s B (ec53842_1252_1_23859 ι ec_h0 d s B h))) (ec53842_1252_1_23822 ι ec_h0 k d s B ec53842_1252_1_7097 Bool.true (nat_lit 218076468058462760209129661381473973340134) (ec53842_1252_1_23821 ι ec_h0 k d s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_6978 (ec53842_1252_1_21288 ι ec_h0 k d s B) (ec53842_1252_1_22024 ι ec_h0 k d s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_1252_1_23174 ι ec_h0 k d s B)) (ec53842_1252_1_23392 ι ec_h0 k d s B)) (ec53842_1252_1_23523 ι ec_h0 k d s B))
    (ec53842_1252_1_23527_s841 ι ec_h0 C c S k genericMarker d s hs B hB (ec53842_1252_1_23806 ι ec_h0 k d s B ec53842_1252_1_11578 ec53842_1252_1_11608 Bool.true Bool.true (ec53842_1252_1_23806 ι ec_h0 k d s B ec53842_1252_1_11366 ec53842_1252_1_11432 Bool.true Bool.false (ec53842_1252_1_22637 ι ec_h0 k d s B (ec53842_1252_1_23822 ι ec_h0 k d s B ec53842_1252_1_10593 Bool.true (nat_lit 91750399) (ec53842_1252_1_23821 ι ec_h0 k d s B (ec53842_1252_1_23734 s B) (ec53842_1252_1_23795 ι ec_h0 d s) ec53842_1252_1_8973 ec53842_1252_1_9004 (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_5812 (ec53842_1252_1_23734 s B) (ec53842_1252_1_21057 ι ec_h0 k d s B) (ec53842_1252_1_21720 ι ec_h0 k d s B)) (ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_5898 (ec53842_1252_1_23795 ι ec_h0 d s) (ec53842_1252_1_21111 ι ec_h0 k d s B) (ec53842_1252_1_21687 ι ec_h0 k d s B)) (ec53842_1252_1_23860 ι ec_h0 d s B hB h)))) (ec53842_1252_1_23157_s841 ι ec_h0 C c S k genericMarker d s hs B)) (ec53842_1252_1_23115_s841 ι ec_h0 C c S k genericMarker d s hs B (ec53842_1252_1_23128_s841 ι ec_h0 C c S k genericMarker d s hs B (ec53842_1252_1_22753 ι ec_h0 C c S k genericMarker d s B (ec53842_1252_1_23822 ι ec_h0 k d s B ec53842_1252_1_10950 Bool.false (nat_lit 91750399) (ec53842_1252_1_22661 ι ec_h0 k d s B (ec53842_1252_1_593 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23764 ι ec_h0 d s) (ec53842_1252_1_23861 ι ec_h0 d s B hB h) (ec53842_1252_1_1266 (ec53842_1252_1_15506 ι ec_h0 d s) ec53842_1252_1_5909
    (ec53842_1252_1_23790 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_23764 ι ec_h0 d s)) ec53842_1252_1_1983 ec53842_1252_1_2035 (ec53842_1252_1_23774 ι ec_h0 d s ec53842_1252_1_464 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23792 ι ec_h0 d s) (ec53842_1252_1_23777 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_23775 ι ec_h0 d s) (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_1652 (nat_lit 2) (ec53842_1252_1_23793 ι ec_h0 d s ec53842_1252_1_69 (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_1555 (ec53842_1252_1_16150 ι ec_h0 d s))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_23775 ι ec_h0 d s) ec53842_1252_1_4202 ec53842_1252_1_2892 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_23775 ι ec_h0 d s) (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23765 ι ec_h0 d s) ec53842_1252_1_1893 ec53842_1252_1_2832 (ec53842_1252_1_23793 ι ec_h0 d s ec53842_1252_1_464 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23792 ι ec_h0 d s) (ec53842_1252_1_23777 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_23775 ι ec_h0 d s) (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_576 ec53842_1252_1_1447 ec53842_1252_1_1230 (ec53842_1252_1_23785 ι ec_h0 d s) (ec53842_1252_1_23774 ι ec_h0 d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 16)) (ec53842_1252_1_23761 ι ec_h0 d s))) (ec53842_1252_1_23791 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_23775 ι ec_h0 d s) ec53842_1252_1_576 (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_1231 ec53842_1252_1_1447 (ec53842_1252_1_23793 ι ec_h0 d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_23761 ι ec_h0 d s)) (ec53842_1252_1_23785 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 24474148811192214834459761967104) ec53842_1252_1_412 (ec53842_1252_1_15127 ι ec_h0 d s) (Nat.add ec53842_1252_1_2600 ec53842_1252_1_1815) ec53842_1252_1_576 (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_673 (ec53842_1252_1_571 ec53842_1252_1_147) (ec53842_1252_1_23788 ι ec_h0 d s) (ec53842_1252_1_23786 ι ec_h0 d s ec53842_1252_1_147 (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_1713 (ec53842_1252_1_23779 ι ec_h0 d s)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_23787 ι ec_h0 d s) ec53842_1252_1_2600 ec53842_1252_1_1815 Bool.true Bool.true (ec53842_1252_1_23770 ι ec_h0 d s ec53842_1252_1_912 (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_1147 ec53842_1252_1_1049 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_23787 ι ec_h0 d s) ec53842_1252_1_576 ec53842_1252_1_761 (nat_lit 6118537202798053708614940491775) (ec53842_1252_1_23786 ι ec_h0 d s
    (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967104)) (ec53842_1252_1_15864 ι ec_h0 d s))) (ec53842_1252_1_15156 ι ec_h0 d s ec53842_1252_1_147 (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_1713 (ec53842_1252_1_23779 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 24474148811192214834459761967112) ec53842_1252_1_652 (ec53842_1252_1_15533 ι ec_h0 d s) (Nat.add ec53842_1252_1_3204 ec53842_1252_1_4175) ec53842_1252_1_912 (ec53842_1252_1_23764 ι ec_h0 d s) (Nat.mul (nat_lit 6118537202798053708614940491775) ec53842_1252_1_1220) (ec53842_1252_1_899 ec53842_1252_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_23766 ι ec_h0 d s) ec53842_1252_1_576 ec53842_1252_1_1220 (nat_lit 6118537202798053708614940491775) (ec53842_1252_1_23773 ι ec_h0 d s)) (ec53842_1252_1_23780 ι ec_h0 d s ec53842_1252_1_52 (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_1567 (ec53842_1252_1_23772 ι ec_h0 d s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_23766 ι ec_h0 d s) ec53842_1252_1_3204 ec53842_1252_1_4175 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_23766 ι ec_h0 d s) ec53842_1252_1_867 (ec53842_1252_1_23790 ι ec_h0 d s) ec53842_1252_1_1620 ec53842_1252_1_1977 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_23766 ι ec_h0 d s) ec53842_1252_1_576 ec53842_1252_1_1064
    (nat_lit 6118537202798053708614940491776) (ec53842_1252_1_23780 ι ec_h0 d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967112)) (ec53842_1252_1_16281 ι ec_h0 d s))) (ec53842_1252_1_23789 ι ec_h0 d s ec53842_1252_1_472 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23783 ι ec_h0 d s) (ec53842_1252_1_23763 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec53842_1252_1_867 (ec53842_1252_1_23753 s B) (ec53842_1252_1_23790 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 24474148811192214834459761967116) ec53842_1252_1_787 (ec53842_1252_1_20215 s B) (Nat.add ec53842_1252_1_3371 ec53842_1252_1_3546) ec53842_1252_1_867 (ec53842_1252_1_23753 s B) (Nat.mul (nat_lit 6118537202798053708614940491776) ec53842_1252_1_1171) (ec53842_1252_1_901 ec53842_1252_1_428) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_23724 s B) ec53842_1252_1_576 ec53842_1252_1_1171 (nat_lit 6118537202798053708614940491776) (ec53842_1252_1_23727 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967116)) (ec53842_1252_1_23725 s B))) (ec53842_1252_1_23745 s B ec53842_1252_1_428 (ec53842_1252_1_23753 s B) (ec53842_1252_1_23738 s B) (ec53842_1252_1_23747 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_23724 s B) ec53842_1252_1_3371 ec53842_1252_1_3546 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_23724 s B) ec53842_1252_1_2986 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_23724 s B) ec53842_1252_1_904 (ec53842_1252_1_23731 s B) ec53842_1252_1_1701 ec53842_1252_1_1766 (ec53842_1252_1_23730 s B ec53842_1252_1_576 ec53842_1252_1_1089 (nat_lit 3059268601399026854307470245888) (ec53842_1252_1_23745 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24474148811192214834459761967116)) (ec53842_1252_1_23725 s B))) (ec53842_1252_1_23727 s B ec53842_1252_1_108 (ec53842_1252_1_23731 s B) ec53842_1252_1_1754 (ec53842_1252_1_23754 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12237074405596107417229885440004) ec53842_1252_1_671 (ec53842_1252_1_20248 s B) (Nat.add ec53842_1252_1_3558 ec53842_1252_1_4668) ec53842_1252_1_904 (ec53842_1252_1_23731 s B) (Nat.mul (nat_lit 3059268601399026854307470245888) ec53842_1252_1_1038) (ec53842_1252_1_915 ec53842_1252_1_10) (ec53842_1252_1_23726 s B (nat_lit 3059268601399026854307470245888) (ec53842_1252_1_23732 s B)) (ec53842_1252_1_23733 s B ec53842_1252_1_10 (ec53842_1252_1_23731 s B) ec53842_1252_1_1787 (ec53842_1252_1_23746 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_23752 s B) ec53842_1252_1_3558 ec53842_1252_1_4668 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841
    (ec53842_1252_1_23752 s B) ec53842_1252_1_3334 Bool.true (nat_lit 65535) (ec53842_1252_1_23748 s B ec53842_1252_1_972 (ec53842_1252_1_23740 s B) ec53842_1252_1_1719 ec53842_1252_1_2011 (ec53842_1252_1_23744 s B ec53842_1252_1_576 ec53842_1252_1_1216 (nat_lit 46680734274277143162650624) (ec53842_1252_1_23733 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12237074405596107417229885440004)) (ec53842_1252_1_20760 s B))) (ec53842_1252_1_23735 s B ec53842_1252_1_348 (ec53842_1252_1_23740 s B) (ec53842_1252_1_23729 s B) (ec53842_1252_1_23739 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 186722937097108572650602508) ec53842_1252_1_1225 (ec53842_1252_1_20351 s B) (Nat.add ec53842_1252_1_3712 ec53842_1252_1_6544) ec53842_1252_1_972 (ec53842_1252_1_23740 s B) (Nat.mul (nat_lit 46680734274277143162650624) ec53842_1252_1_1424) (ec53842_1252_1_1353 ec53842_1252_1_275) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_23749 s B) ec53842_1252_1_576 ec53842_1252_1_1424 (nat_lit 46680734274277143162650624) (ec53842_1252_1_23751 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 186722937097108572650602508)) (ec53842_1252_1_23750 s B))) (ec53842_1252_1_23743 s B ec53842_1252_1_275 (ec53842_1252_1_23740 s B) ec53842_1252_1_1494 (ec53842_1252_1_23737 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_23741 s B ec53842_1252_1_3712 ec53842_1252_1_6544 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_23749 s B) ec53842_1252_1_972 (ec53842_1252_1_12272 s) ec53842_1252_1_2056 ec53842_1252_1_2262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_23749 s B) ec53842_1252_1_576 ec53842_1252_1_1512 (nat_lit 46680734274277143162650624) (ec53842_1252_1_23743 s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 186722937097108572650602508)) (ec53842_1252_1_23750 s B))) (ec53842_1252_1_23751 s B ec53842_1252_1_517 (ec53842_1252_1_12272 s) (ec53842_1252_1_23728 s B) (ec53842_1252_1_23736 s B)) (ec53842_1252_1_18233_s841 ι ec_h0 C c S k genericMarker d s hs)) (ec53842_1252_1_23741 s B ec53842_1252_1_2593 ec53842_1252_1_5301 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_23749 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19754 B) (nat_lit 0) ec53842_1252_1_2439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_23749 s B)) (ec53842_1252_1_23751 s B ec53842_1252_1_705 (ec53842_1252_1_19754 B) (ec53842_1252_1_23722 s B) (ec53842_1252_1_23742 s B)) (ec53842_1252_1_20037 B hB)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_23749 s B) (ec53842_1252_1_23723 s B) (ec53842_1252_1_23740 s B) ec53842_1252_1_4008 ec53842_1252_1_2086 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_23749 s B) (ec53842_1252_1_12272 s)
    (ec53842_1252_1_19754 B) ec53842_1252_1_2144 ec53842_1252_1_2502 (ec53842_1252_1_23743 s B ec53842_1252_1_517 (ec53842_1252_1_12272 s) (ec53842_1252_1_23728 s B) (ec53842_1252_1_23736 s B)) (ec53842_1252_1_23743 s B ec53842_1252_1_705 (ec53842_1252_1_19754 B) (ec53842_1252_1_23722 s B) (ec53842_1252_1_23742 s B))) (ec53842_1252_1_23751 s B ec53842_1252_1_275 (ec53842_1252_1_23740 s B) ec53842_1252_1_1494 (ec53842_1252_1_23737 s B)) (ec53842_1252_1_23757 s B hB))))))) (ec53842_1252_1_23748 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_23740 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_23731 s B) ec53842_1252_1_965) ec53842_1252_1_2176 ec53842_1252_1_3080 (ec53842_1252_1_23744 s B (ec53842_1252_1_23740 s B) ec53842_1252_1_1897 (nat_lit 65536) (ec53842_1252_1_23733 s B ec53842_1252_1_348 (ec53842_1252_1_23740 s B) (ec53842_1252_1_23729 s B) (ec53842_1252_1_23739 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_23752 s B) (ec53842_1252_1_23731 s B) ec53842_1252_1_965 ec53842_1252_1_1511 ec53842_1252_1_1404 (ec53842_1252_1_23735 s B ec53842_1252_1_10 (ec53842_1252_1_23731 s B) ec53842_1252_1_1787 (ec53842_1252_1_23746 s B)) (ec53842_1252_1_23726 s B (nat_lit 1048576) (ec53842_1252_1_23732 s B))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_23731 s B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec53842_1252_1_23731 s B) (ec53842_1252_1_23758 s B hB)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_23724 s B) (ec53842_1252_1_19828 s B) (ec53842_1252_1_23753 s B) ec53842_1252_1_1851 ec53842_1252_1_1899 (ec53842_1252_1_23730 s B (ec53842_1252_1_23731 s B) ec53842_1252_1_1572 (nat_lit 2) (ec53842_1252_1_23745 s B ec53842_1252_1_108 (ec53842_1252_1_23731 s B) ec53842_1252_1_1754 (ec53842_1252_1_23754 s B))) (ec53842_1252_1_23727 s B ec53842_1252_1_428 (ec53842_1252_1_23753 s B) (ec53842_1252_1_23738 s B) (ec53842_1252_1_23747 s B)) (ec53842_1252_1_20375 s B)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 (ec53842_1252_1_23753 s B) (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23859 ι ec_h0 d s B h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_23766 ι ec_h0 d s) (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23765 ι ec_h0 d s) ec53842_1252_1_1838 ec53842_1252_1_2825 (ec53842_1252_1_23780 ι ec_h0 d s ec53842_1252_1_472 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23783 ι ec_h0 d s) (ec53842_1252_1_23763 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_23766 ι ec_h0 d s) (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_576 ec53842_1252_1_1688 ec53842_1252_1_1220 (ec53842_1252_1_23789 ι ec_h0 d s ec53842_1252_1_52 (ec53842_1252_1_23764 ι ec_h0 d s) ec53842_1252_1_1567 (ec53842_1252_1_23772 ι ec_h0 d s)) (ec53842_1252_1_23773 ι ec_h0 d s))
    (ec53842_1252_1_23791 ι ec_h0 d s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_23787 ι ec_h0 d s) ec53842_1252_1_1031 Bool.true (nat_lit 6118537202798053708614940491773) (ec53842_1252_1_23770 ι ec_h0 d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_673 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_23787 ι ec_h0 d s)) (ec53842_1252_1_23788 ι ec_h0 d s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))))))))))))))))))))))

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23862_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23862_s841_oai
