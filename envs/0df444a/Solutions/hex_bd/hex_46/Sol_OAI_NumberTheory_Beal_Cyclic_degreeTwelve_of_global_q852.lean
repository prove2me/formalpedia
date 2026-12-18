-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.degreeTwelve_of_global_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:53:09.635522+00:00
-- url     : https://prove2.me/submissions/cc71f938-bd3a-49cc-a33f-0ba98f812456

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6f.hex_74.Def_OAIQ852BL005
import Theorems.hex_09.hex_6d.Thm_OAI_NumberTheory_Beal_PrimitiveSum_cab_q852

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Cover
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

namespace Shape

-- q852 port: named copy of Lean's auxiliary `delta._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `weightLog._proof_3` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 11) (instOfNatNat (nat_lit 11)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `weightLog._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end Shape

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimitiveSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared interface for estimates on primitive sums -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {a b c k m : ℕ}

namespace PrimitiveSum

lemma a_le (h : PrimitiveSum a b c) : a ≤ b+c := by have := h.eqn; omega
lemma c_le (h : PrimitiveSum a b c) : c ≤ a+b := h.cab_q852.a_le

end PrimitiveSum

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

-- q852 port: named copy of Lean's auxiliary `vd._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Shape
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Basic identities for square and hexagon roots.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

variable (s : Shape) {K L : Type*} [Field K] [Field L]

lemma n_prime : s.n.Prime := by cases s <;> unfold n <;> decide

lemma n_pos : 0 < s.n := s.n_prime.pos

lemma exists_root (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ w : K, s.Root w := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((s.e:K)^2 - 4) (show 0 < 2 by decide)
  exact ⟨(d - s.e)/2, by unfold Root; linear_combination hd / 4⟩

lemma no_real_root (w : ℝ) : ¬ s.Root w := by
  cases s <;> simp [Root, e] <;> nlinarith [sq_nonneg (w + 1/2)]

namespace Root

variable {s} {w z : K}

lemma map (h : s.Root w) (σ : K →+* L) : s.Root (σ w) := by
  simpa [Root] using congrArg σ h

lemma cases (h : s.Root w) (hz : s.Root z) : z = w ∨ z = -w - s.e := by
  rw [← sub_eq_zero (a := z), ← sub_eq_zero (a := z) (b := -w - _), ← mul_eq_zero]
  unfold Root at *
  linear_combination hz - h

lemma mul (h : s.Root w) : w * (-w - s.e) = 1 := by
  unfold Root at *
  linear_combination -h

open scoped ComplexConjugate

lemma conj_ne {w : ℂ} (h : s.Root w) : conj w ≠ w := by
  intro he
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  apply s.no_real_root x
  unfold Root at *
  exact_mod_cast h

lemma «conj» {w : ℂ} (h : s.Root w) : conj w = -w - s.e :=
  (h.cases (h.map (starRingEnd ℂ))).resolve_left h.conj_ne

lemma norm {w : ℂ} (h : s.Root w) : ‖w‖ = 1 := by
  have hh := congrArg (‖·‖) h.mul
  rw [← h.conj, norm_mul, norm_one, Complex.norm_conj] at hh
  nlinarith [norm_nonneg w]

end Root
end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Valuation
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {p : ℕ} {a b c : ℝ}

variable {K : Type*} [NormedField K] {x y : K}

theorem VBound.zero : VBound p (0 : K) a := by
  rw [VBound, norm_zero]
  positivity

theorem VExact.one : VExact p (1 : K) 0 := by simp [VExact]

theorem VBound.of_norm_le (hx : VBound p x a) (h : ‖y‖ ≤ ‖x‖) : VBound p y a :=
  h.trans hx

theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx

theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by
  rwa [VBound, norm_neg]

theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by
  rwa [VExact, norm_neg]

theorem VBound.add [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x + y) a :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem VBound.sub [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable [hp : Fact p.Prime]

private theorem p_one : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans p_one

theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx ((Real.rpow_le_rpow_left_iff p_one).2 (neg_le_neg h))

theorem VBound.add_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x + y) (min a b) :=
  (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))

theorem VExact.bound_iff (hx : VExact p x a) : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff p_one, neg_le_neg_iff]

theorem VExact.unique (hx : VExact p x a) (hx' : VExact p x b) : a = b :=
  le_antisymm (hx'.bound_iff.mp hx.bound) (hx.bound_iff.mp hx'.bound)

theorem VExact.norm_lt (hx : VExact p x a) (hy : VBound p y b) (h : a < b) :
    ‖y‖ < ‖x‖ := by
  rw [hx]
  exact lt_of_le_of_lt hy ((Real.rpow_lt_rpow_left_iff p_one).mpr (neg_lt_neg h))

theorem VExact.add_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x + y) a := by
  have hlt := hx.norm_lt hy h
  rw [VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, hx]

theorem VExact.ne (hx : VExact p x a) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos p_pos _

theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (x * y) (a + b) := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add p_pos]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

theorem VExact.mul (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x * y) (a + b) := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add p_pos, hx, hy]

theorem VExact.inv (hx : VExact p x a) : VExact p x⁻¹ (-a) := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg p_pos.le]

theorem VBound.div (hx : VBound p x a) (hy : VExact p y b) :
    VBound p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem VExact.div (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem VExact.cancel_left (hx : VExact p x a) (h : VBound p (x * y) (a + b)) :
    VBound p y b := by
  simpa only [mul_div_cancel_left₀ _ hx.ne, add_sub_cancel_left] using h.div hx

theorem VBound.pow (hx : VBound p x a) (n : ℕ) : VBound p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one.bound
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.pow (hx : VExact p x a) (n : ℕ) : VExact p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.of_log (hx : x ≠ 0) : VExact p x (-log ‖x‖ / log p) := by
  rw [VExact, Real.rpow_def_of_pos p_pos, neg_div, neg_neg, mul_div_cancel₀ _
    (Real.log_pos p_one).ne', Real.exp_log (norm_pos_iff.mpr hx)]

theorem VExact.exists (hx : x ≠ 0) : ∃ a, VExact p x a :=
  ⟨_, VExact.of_log hx⟩

theorem VExact.of_pow {n : ℕ} (hx : VExact p (x^n) a) (hn : n ≠ 0) :
    VExact p x (a/n) := by
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x)
    (fun h => hx.ne (by rw [h, zero_pow hn]))
  rw [hx.unique (hb.pow n), mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  exact hb

theorem VBound.coe {x : PadicAlgCl p} (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound] using h

theorem VExact.coe {x : PadicAlgCl p} (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact] using h

theorem VExact.padic {x : ℚ_[p]} (hx : x ≠ 0) :
    VExact p (algebraMap ℚ_[p] (PadicAlgCl p) x) x.valuation := by
  rw [VExact, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hx,
    ← Int.cast_neg, Real.rpow_intCast]

theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValNat p n) := by
  simpa only [map_natCast, Padic.valuation_natCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.self : VExact p (p : PadicAlgCl p) 1 := by
  simpa only [padicValNat.self hp.out.one_lt, Nat.cast_one] using
    VExact.natCast (p:=p) hp.out.ne_zero

theorem VExact.prime {q : ℕ} (hq : Nat.Prime q) :
    VExact p (q : PadicAlgCl p) (if p = q then 1 else 0) := by
  split
  next h => subst q; exact VExact.self
  next h =>
    have hv : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr h)
    simpa only [hv, Nat.cast_zero] using VExact.natCast (p:=p) hq.ne_zero

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Algebra
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}

/-! ## Fixed jet, linear proxy for the derivative -/

theorem VBound.congr {K : Type*} [Norm K] {x y : K} {p : ℕ}
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx

namespace Jet

theorem D_zero (j : Jet p) : j.D 0 = 0 := by
  simpa using j.add 0 0

theorem D_one (j : Jet p) : VBound p (j.D 1) 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem add_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D (x + y) - j.D x - j.D y) a :=
  (j.add x y).trans (max_le hx hy)

theorem mul_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (j.D (x * y) - x * j.D y - y * j.D x) (a + b) := by
  have h := j.mul x y
  rw [← norm_mul] at h
  exact h.trans (hx.mul hy)

theorem proxy (j : Jet p) (hx : VBound p x a) : j.Proxy x (j.D x) a :=
  ⟨hx, by rw [sub_self]; exact VBound.zero⟩

namespace Proxy

variable {j : Jet p} {dx dy : ℂ_[p]}

theorem mono (hx : j.Proxy x dx a) (h : b ≤ a) : j.Proxy x dx b :=
  ⟨hx.val.mono h, hx.err.mono h⟩

theorem zero : j.Proxy 0 0 a :=
  ⟨VBound.zero, by rw [D_zero, sub_zero]; exact VBound.zero⟩

theorem one : j.Proxy 1 0 0 :=
  ⟨VExact.one.bound, by rw [sub_zero]; exact j.D_one⟩

theorem add (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x+y) (dx+dy) a := by
  refine ⟨hx.val.add hy.val, ?_⟩
  apply (((j.add_err hx.val hy.val).add hx.err).add hy.err).congr
  ring

theorem neg (hx : j.Proxy x dx a) : j.Proxy (-x) (-dx) a := by
  refine ⟨hx.val.neg, ?_⟩
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply ((h.add hx.err).neg).congr
  ring

theorem mul (hx : j.Proxy x dx a) (hy : j.Proxy y dy b) :
    j.Proxy (x*y) (x*dy+y*dx) (a+b) := by
  refine ⟨hx.val.mul hy.val, ?_⟩
  apply (((j.mul_err hx.val hy.val).add (hx.val.coe.mul hy.err)).add
    (hx.err.mul hy.val.coe)).congr
  ring

theorem der_iff (hx : j.Proxy x dx a) (h : b ≤ a) :
    VBound p (j.D x) b ↔ VBound p dx b := by
  constructor
  · intro hD
    simpa using hD.sub (hx.err.mono h)
  · intro hd
    simpa using (hx.err.mono h).add hd

theorem pow (hx : j.Proxy x dx a) (n : ℕ) :
    j.Proxy (x^n) (n * (x : ℂ_[p])^(n-1) * dx) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, Nat.cast_succ, add_mul _ _ a, one_mul a, Nat.add_sub_cancel]
    convert ih.mul hx using 1
    all_goals try with_reducible_and_instances rfl
    simp only [PadicComplex.coe_eq, map_pow]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem inv (hx : j.Proxy x dx a) (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) (-a) := by
  have hv := he.inv.bound
  refine ⟨hv, ?_⟩
  have h := hx.mul (j.proxy hv)
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  rw [add_neg_cancel]
  apply ((h.der_iff le_rfl).mp j.D_one).congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := he.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

end Proxy

end Jet

/-! ## Rules for uniform bounds -/

theorem JExact.bound (hx : JExact x a d) : JBound x a d :=
  ⟨hx.val.bound, hx.der⟩

theorem JBound.tighten (hx : JBound x a d) (h : VBound p x b) : JBound x b d :=
  ⟨h, hx.der⟩

theorem JBound.exact (hx : JBound x a d) (h : VExact p x b) : JExact x b d :=
  ⟨h, hx.der⟩

theorem JBound.mono (hx : JBound x a d) (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  ⟨hx.val.mono h, fun j => (hx.der j).mono h'⟩

theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  ⟨hx.val, fun j => (hx.der j).mono h⟩

theorem JBound.der_val (hx : JBound x a d) : VBound p x d := by
  let j : Jet p := {
    D := fun x => (x : ℂ_[p])
    add := by
      intro x y
      simp only [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero]
      positivity
    mul := by
      intro x y
      simp only [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
      exact (mul_comm ..).le
  }
  simpa [VBound, j] using hx.der j

theorem JExact.le (hx : JExact x a d) : d ≤ a :=
  hx.val.bound_iff.mp hx.bound.der_val

theorem JBound.zero : JBound (0 : PadicAlgCl p) a d :=
  ⟨VBound.zero, fun j => by rw [j.D_zero]; exact VBound.zero⟩

theorem JExact.one : JExact (1 : PadicAlgCl p) 0 0 :=
  ⟨VExact.one, Jet.D_one⟩

theorem JBound.add (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x+y) a d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  have h := (j.proxy hx.der_val).add (j.proxy hy.der_val)
  exact (h.der_iff le_rfl).mpr ((hx.der j).add (hy.der j))

theorem JBound.add_min (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x+y) (min a b) (min d e) :=
  (hx.mono (min_le_left ..) (min_le_left ..)).add
    (hy.mono (min_le_right ..) (min_le_right ..))

theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d :=
  hx.bound.neg.exact hx.val.neg

theorem JBound.sub (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x-y) a d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem JExact.add_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x+y) a (min d e) :=
  (hx.bound.add_min hy).exact (hx.val.add_of_lt hy.val h)

theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x*y) (a+b) (min (a+e) (b+d)) := by
  refine ⟨hx.val.mul hy.val, fun j => ?_⟩
  have h := (j.proxy hx.val).mul (j.proxy hy.der_val)
  exact (h.der_iff (min_le_left ..)).mpr
    ((hx.val.coe.mul (hy.der j)).add_min (hy.val.coe.mul (hx.der j)))

theorem JExact.mul (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x*y) (a+b) (min (a+e) (b+d)) :=
  (hx.bound.mul hy.bound).exact (hx.val.mul hy.val)

theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) (d - 2*a) := by
  refine ⟨hx.val.inv, fun j => ?_⟩
  rw [((j.proxy hx.val.bound).inv hx.val).der_iff (by linarith [hx.le])]
  exact (((hx.val.coe.inv.pow 2).neg.bound).mul (hx.der j)).mono (by push_cast <;> linarith)

theorem JBound.div (hx : JBound x a d) (hy : JExact y b e) :
    JBound (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem JBound.mul_loss (hx : JBound x a (a-d)) (hy : JBound y b (b-d)) :
    JBound (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JBound.div_loss (hx : JBound x a (a-d)) (hy : JExact y b (b-d)) :
    JBound (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JExact.div (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv

theorem JExact.mul_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono (le_min (by linarith) (by linarith))

theorem JExact.div_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono (le_min (by linarith) (by linarith))

theorem JExact.pow_loss (hx : JExact x a (a-d)) (n : ℕ) :
    JExact (x^n) (n*a) (n*a-d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one.mono (by linarith [hx.le])
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_loss hx

theorem JExact.of_pow {n : ℕ} (hx : JExact (x^n) a (a-d))
    (hn : VExact p (n : PadicAlgCl p) b) : JExact x (a/n) (a/n-d-b) := by
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have he := hx.val.of_pow hn0
  refine ⟨he, fun j => ?_⟩
  have hf := hn.coe.mul (he.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast] at hf
  apply hf.cancel_left
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, mul_div_cancel₀ _ hnR]
  have hproxy := (j.proxy he.bound).pow n
  rw [mul_div_cancel₀ _ hnR] at hproxy
  exact ((hproxy.der_iff hx.le).mp (hx.der j)).mono (by linarith)

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Cast
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

theorem JBound.natCast (n : ℕ) : JBound (n : PadicAlgCl p) 0 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add JExact.one.bound

theorem JBound.intCast (n : ℤ) : JBound (n : PadicAlgCl p) 0 0 := by
  cases n with
  | ofNat n => simpa using (natCast (p:=p) n)
  | negSucc n => simpa using (natCast (p:=p) (n+1)).neg

theorem JExact.self : JExact (p : PadicAlgCl p) 1 (1-1) := by
  rw [sub_self]
  exact (JBound.natCast p).exact VExact.self

theorem JExact.natCast {n : ℕ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValNat p n) (padicValNat p n - 1 : ℝ) := by
  refine ⟨VExact.natCast hn, ?_⟩
  generalize hm : padicValNat p n = m
  obtain ⟨k,hk⟩ : p^m ∣ n := hm ▸ pow_padicValNat_dvd
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  have h := (self (p:=p)).pow_loss m
  have h' := h.bound.mul_loss ((JBound.natCast k).mono le_rfl (by norm_num))
  rw [mul_one, add_zero] at h'
  exact h'.der

theorem JExact.intCast {n : ℤ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValInt p n) (padicValInt p n - 1 : ℝ) := by
  cases n with
  | ofNat n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n) (by simpa using hn))
  | negSucc n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n+1) (by omega)).neg

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Peel
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {h m w : ℝ}

/-- Keep full precision by not subtracting 1 after powering but using the
known proximity to 1 at the input. -/
theorem Jet.Proxy.pow_sub_one {j : Jet p} {dx : ℂ_[p]}
    (hx : j.Proxy (x - 1) dx h) (hh : 0 ≤ h) (n : ℕ) :
    j.Proxy (x^n - 1) (n * (x : ℂ_[p])^(n-1) * dx) h := by
  have hx' : j.Proxy x dx 0 := by simpa using (hx.mono hh).add one
  induction n with
  | zero => simpa using (zero (j:=j) (a:=h))
  | succ n ih =>
    have h₁ := ih.mul hx'
    rw [add_zero] at h₁
    convert h₁.add hx using 1
    · ring
    · simp only [PadicComplex.coe_eq, map_sub, map_pow, map_one, Nat.cast_succ, Nat.succ_sub_one]
      cases n with
      | zero => simp
      | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem JBound.peel_one {n : ℕ} (hx : JBound (x^n - 1) m (m-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-1) (m-w)) (hm : w < m) :
    JBound (x-1) (m-w) (m-w-1) := by
  have hunit : VExact p x 0 := by
    simpa using VExact.one.add_of_lt hnear (sub_pos.mpr hm)
  refine ⟨hnear, fun j => ?_⟩
  have hproxy := (j.proxy hnear).pow_sub_one (sub_nonneg.mpr hm.le) n
  have hcoeff := hn.coe.mul (hunit.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast, mul_zero, add_zero] at hcoeff
  apply hcoeff.cancel_left
  rw [show w + (m-w-1) = m-1 by ring]
  exact (hproxy.der_iff (by linarith)).mp (hx.der j)

theorem JBound.peel {n : ℕ} (hx : JBound (x^n - y^n) m (m-1))
    (hy : JExact y 0 (0-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-y) (m-w)) (hm : w < m) :
    JBound (x-y) (m-w) (m-w-1) := by
  have hne := hy.val.ne
  have hz := hx.div_loss (hy.pow_loss n)
  rw [sub_div, div_self (pow_ne_zero n hne), ← div_pow, mul_zero, sub_zero] at hz
  have hnear' := hnear.div hy.val
  rw [sub_div, div_self hne, sub_zero] at hnear'
  have h := (hz.peel_one hn hw hnear' hm).mul_loss hy.bound
  rwa [sub_mul, div_mul_cancel₀ _ hne, one_mul, add_zero] at h

theorem VExact.two : VExact p (2 : PadicAlgCl p) (if p = 2 then 1 else 0) := by
  simpa only [Nat.cast_ofNat] using VExact.prime (p:=p) Nat.prime_two

theorem VExact.two_le (h : VExact p (2 : PadicAlgCl p) w) : w ≤ 1 := by
  rw [h.unique two]
  split <;> norm_num

theorem JExact.two_of (h : VExact p (2 : PadicAlgCl p) w) :
    JExact (2 : PadicAlgCl p) w (w-1) := by
  have hb := JBound.natCast (p:=p) 2
  rw [Nat.cast_ofNat] at hb
  exact (hb.exact h).mono (sub_nonpos.mpr h.two_le)

private theorem peel_sq_aux (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w)
    (hl : ‖x-y‖ ≤ ‖x+y‖) :
    JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1) := by
  have he : JExact (2*y) w (w-1) := by
    simpa only [add_zero] using (JExact.two_of ht).mul_loss hy
  have eq : x+y - (x-y) = 2*y := by ring
  have hle : ‖2*y‖ ≤ ‖x+y‖ := by
    rw [← eq, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg, max_eq_left hl]
  have near : VBound p (x-y) (m-w) := by
    apply he.val.cancel_left
    rw [add_sub_cancel]
    apply hx.val.bound.of_norm_le
    rw [sq_sub_sq, norm_mul, norm_mul (x+y)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h₁ := hx.bound.peel hy (by simpa using ht) ht.two_le near hm
  have h₂ : JBound (x+y) w (w-1) := by
    rw [← sub_add_cancel (x+y) (x-y), eq]
    exact he.bound.add (h₁.mono hm' (by linarith))
  have h₂v : VExact p (x+y) w := le_antisymm h₂.val (by rwa [← he.val])
  have h₁v := hx.val.div h₂v
  rw [sq_sub_sq, mul_div_cancel_left₀ _ h₂v.ne] at h₁v
  exact ⟨h₁.exact h₁v, h₂.exact h₂v⟩

theorem JExact.peel_sq (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1)) ∨
    (JExact (x+y) (m-w) (m-w-1) ∧ JExact (x-y) w (w-1)) := by
  rcases le_total ‖x-y‖ ‖x+y‖ with h|h
  · exact Or.inl (peel_sq_aux hx hy ht hm hm' h)
  · right
    rw [← sub_neg_eq_add, sub_eq_add_neg x y]
    exact peel_sq_aux (by rwa [neg_sq]) hy.neg ht hm hm'
      (by rwa [sub_neg_eq_add, ← sub_eq_add_neg])

theorem JExact.peel_sq_one (hx : JExact (x^2 - 1) m (m-1))
    (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-1) (m-w) (m-w-1) ∧ JExact (x+1) w (w-1)) ∨
    (JExact (x+1) (m-w) (m-w-1) ∧ JExact (x-1) w (w-1)) :=
  peel_sq (by rwa [one_pow]) (one.mono (by norm_num)) ht hm hm'

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalRoot
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

theorem Jet.proxy_nat {p : ℕ} [Fact p.Prime] (j : Jet p) (n : ℕ) : j.Proxy (n : PadicAlgCl p) 0 0 :=
  ⟨(JBound.natCast n).val, by rw [sub_zero]; exact (JBound.natCast n).der j⟩

namespace Cyclic.Shape

variable (s : Shape) (p : ℕ)

theorem wild_nonneg : 0 ≤ s.wild p := by unfold wild; split <;> norm_num

theorem wild_le : s.wild p ≤ 1 := by unfold wild; split <;> norm_num

theorem vd_nonneg : 0 ≤ s.vd p := by
  have := s.wild_nonneg p
  cases s <;> simp [vd] <;> linarith

theorem vd_le : s.vd p ≤ 1 := by
  have := s.wild_le p
  cases s <;> simp [vd] <;> linarith

theorem vf_le (b : Bool) : s.vf p b ≤ s.vd p := by
  unfold vf
  split_ifs <;> linarith [s.vd_nonneg p]

variable [Fact p.Prime]

theorem val_n : VExact p (s.n : PadicAlgCl p) (s.wild p) :=
  VExact.prime s.n_prime

theorem exact_eps (b : Bool) : JExact (ε b : PadicAlgCl p) 0 0 := by
  cases b
  · exact JExact.one.neg
  · exact JExact.one

variable {s p} {w : PadicAlgCl p}

theorem Root.padicUnit (hw : s.Root w) : VExact p w 0 := by
  have h : VExact p (w ^ s.n) 0 := by
    cases s <;> simp [n] <;> simp [Root, e] at hw
    · rw [show w^2 = -1 by linear_combination hw]
      exact VExact.one.neg
    · rw [show w^3 = 1 by linear_combination (w-1)*hw]
      exact VExact.one
  simpa using h.of_pow s.n_pos.ne'

theorem Root.val_det (hw : s.Root w) : VExact p (s.det w) (s.vd p) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := VExact.two.mul hw.padicUnit
    rw [add_zero] at h
    exact h
  | hex =>
    have h : VExact p ((hex.det w)^2) (hex.wild p) := by
      have hs : (hex.det w)^2 = -(hex.n : PadicAlgCl p) := by
        simp [Root, det, vel, e, n] at *
        linear_combination 4*hw
      rw [hs]
      exact (hex.val_n p).neg
    simpa [vd] using h.of_pow (by decide)

theorem Root.jet (hw : s.Root w) : JExact w 0 (-s.vd p) := by
  refine ⟨hw.padicUnit, fun j ↦ ?_⟩
  apply hw.val_det.coe.cancel_left
  rw [add_neg_cancel]
  have h₁ := j.proxy hw.padicUnit.bound
  have h₂ := h₁.pow 2
  have h₃ := (j.proxy_nat s.e).mul h₁
  rw [mul_zero] at h₂
  rw [add_zero] at h₃
  have h := (h₂.add h₃).add Jet.Proxy.one
  unfold Root at hw
  rw [hw] at h
  apply ((h.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)).congr
  simp [PadicComplex.coe_eq, det, vel]
  ring

theorem Root.loss (hw : s.Root w) : JExact w 0 (0-1) :=
  hw.jet.mono (by linarith [s.vd_le p])

end Cyclic.Shape
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Global
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

-- q852 port: named copy of Lean's auxiliary `budget._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_PrimeSum
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Convenience lemmas for prime sums and valuations. -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Function

namespace HasPrimeSum

variable {f g : Nat.Primes → ℝ} {x y : ℝ}

lemma add (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p + g p) (x + y) := by
  refine ⟨h.fin.add k.fin, ?_⟩
  rw [← h.eq, ← k.eq]
  simp only [primeSum, add_mul]
  exact finsum_add_distrib (h.fin.mul_left _) (k.fin.mul_left _)

lemma neg (h : HasPrimeSum f x) : HasPrimeSum (fun p => -f p) (-x) := by
  refine ⟨h.fin.neg, ?_⟩
  rw [← h.eq]
  simp only [primeSum, neg_mul, finsum_neg_distrib]

lemma sub (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p - g p) (x - y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma const_mul (r : ℝ) (h : HasPrimeSum f x) :
    HasPrimeSum (fun p => r * f p) (r * x) := by
  refine ⟨h.fin.mul_right (fun _ => r), ?_⟩
  rw [← h.eq]
  simp only [primeSum, mul_assoc, ← mul_finsum]

lemma div_const (h : HasPrimeSum f x) (r : ℝ) :
    HasPrimeSum (fun p => f p / r) (x / r) := by
  simpa only [div_eq_inv_mul] using h.const_mul r⁻¹

lemma factorization (n : ℕ) :
    HasPrimeSum (fun p => (n.factorization p.val : ℝ)) (log n) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (a : ℝ)) (by simp))
      |>.comp_of_injective (g := fun p : Nat.Primes => p.val) Subtype.val_injective
  · rw [log_nat_eq_sum_factorization]
    refine (finsum_subtype_eq_finsum_cond (f := fun p => (n.factorization p : ℝ) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)

lemma single {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasPrimeSum (fun q => if q.val = p then x else 0) (x * log p) := by
  let r : Nat.Primes := ⟨p, hp⟩
  have ne (q : Nat.Primes) (h : q ≠ r) : q.val ≠ p := fun e => h (Subtype.ext e)
  constructor
  · refine (Set.finite_singleton r).subset ?_
    intro q h
    by_contra e
    exact h (ite_eq_right (ne q (by simpa using e)))
  · rw [primeSum, finsum_eq_single _ r]
    · simp [r]
    · exact fun q h => by simp [ne q h]

lemma one {p : ℕ} (hp : p.Prime) :
    HasPrimeSum (fun q => if q.val = p then 1 else 0) (log p) := by
  simpa only [one_mul] using single hp 1

lemma two : HasPrimeSum (fun q => if q.val = 2 then 1 else 0) (log 2) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_two

lemma three : HasPrimeSum (fun q => if q.val = 3 then 1 else 0) (log 3) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_three

end HasPrimeSum

variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}

lemma _root_.OAI.NumberTheory.Beal.VExact.padVal (h : VExact p x c) : padVal x = c := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [Cyclic.padVal, h, log_rpow (by linarith), neg_mul, neg_neg,
      mul_div_cancel_right₀ _ (log_pos hp').ne']

lemma _root_.OAI.NumberTheory.Beal.JExact.padVal (h : JExact x c d) : padVal x = c := h.val.padVal

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Score
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

theorem score_scale (q σ c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ (t*c) (t*d) = t * score q σ c d := by
  unfold score
  rw [show t*d * (2*(t*c)-t*d) = t^2 * (d * (2*c-d)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

theorem score_scale_one (q σ d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ t (t*d) = t * score q σ 1 d := by
  simpa using score_scale q σ 1 d ht

theorem Local.scaled {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {gain : ℝ}
    (short : Bool) {m : ℝ} (t d j : ℝ)
    (h : JBound (x - ε short) m (m - 1))
    (hm : s.vd p.val < m - s.wild p.val)
    (ht : 0 ≤ t) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : t ≤ s.depth p.val short m)
    (hd : t*d ≤ s.depth p.val short m - 1)
    (hj : j ≤ score q (s.weightLog short) 1 d)
    (hg : gain ≤ 2 * s.vf p.val short + t * j) :
    Local s p q x gain := by
  apply Local.active short t (t*d) h hm hc hd (by positivity) (mul_le_of_le_one_right ht hd1)
  rw [score_scale_one _ _ _ ht]
  exact hg.trans (by gcongr)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Raw
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Raw fractions for the `beal_num` tactic.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

namespace Q

theorem den_pos (a : Q) : 0 < a.den :=
  Nat.succ_le_iff.mp (le_max_right ..)

theorem pos (a : Q) : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos

theorem val_mk (n : Int) (d : Nat) (h : 0 < d) :
    val ⟨n, d⟩ = n / (d : ℝ) := by
  simp [val, den, Nat.max_eq_left (show 1 ≤ d from h)]

variable (a b : Q)

@[simp] theorem ble_spec : a.ble b = true ↔ a.val ≤ b.val := by
  rw [val, val, div_le_div_iff₀ a.pos b.pos, ble, decide_eq_true_eq]
  norm_cast

@[simp] theorem val_min : (a.min b).val = Min.min a.val b.val := by
  simp only [min, ble_spec]; split <;> simp <;> linarith

@[simp] theorem val_max : (a.max b).val = Max.max a.val b.val := by
  simp only [max, ble_spec]; split <;> simp <;> linarith

@[simp] theorem val_neg : a.neg.val = -a.val := by
  rw [neg, val_mk _ _ a.den_pos, val, Int.cast_neg, neg_div]

@[simp] theorem val_add : (a.add b).val = a.val + b.val := by
  rw [add, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_add_div _ _ a.pos.ne' b.pos.ne']
  push_cast
  ring

@[simp] theorem val_mul : (a.mul b).val = a.val * b.val := by
  rw [mul, val_mk _ _ (Nat.mul_pos a.den_pos b.den_pos), val, val,
    div_mul_div_comm]
  push_cast
  rfl

@[simp] theorem val_inv : a.inv.val = a.val⁻¹ := by
  rw [show a.val = a.n / (a.den : ℝ) from rfl, inv, inv_div]
  split
  next h => simp [h]
  next h =>
    rw [val_mk _ _ (Int.natAbs_pos.mpr h), show (a.n.natAbs : ℝ) = |(a.n : ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    split
    next hn =>
      push_cast
      rw [abs_of_nonneg (by exact_mod_cast hn)]
    next hn =>
      push_cast
      rw [abs_of_nonpos (by exact_mod_cast (not_le.mp hn).le), neg_div_neg_eq]

@[simp] theorem val_pow (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp only [pow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [val_mk _ _ (pow_pos a.den_pos k), val, div_pow, Nat.cast_pow (α:=ℝ)]
  congr 1
  by_cases h : a.n < 0
  · have hn : (a.n : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [h, true_and, ← Nat.odd_iff]
    split
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, hk.neg_pow, neg_neg]
    next hk =>
      push_cast
      rw [abs_of_nonpos hn, (Nat.not_odd_iff_even.mp hk).neg_pow]
  · have hn : 0 ≤ (a.n : ℝ) := by exact_mod_cast not_lt.mp h
    rw [ite_eq_right (fun hh => h hh.1)]
    push_cast
    rw [abs_of_nonneg hn]

end Q
end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Interval
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Interval rules for `beal_num`.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

@[simp] theorem Q.lt_spec (a b : Q) : a.lt b = true ↔ a.val < b.val := by
  simp only [lt, Bool.not_eq_true', ← Bool.not_eq_true, Q.ble_spec, not_le]

variable {x y : ℝ} {a b : I}

theorem P.neg (hx : P x a) : P (-x) a.neg := by
  simpa [P,I.neg] using And.intro hx.2 hx.1

theorem P.add (hx : P x a) (hy : P y b) : P (x+y) (a.add b) := by
  simp only [P,I.add,Q.val_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem P.sub (hx : P x a) (hy : P y b) : P (x-y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem P.max (hx : P x a) (hy : P y b) : P (max x y) (a.max b) := by
  simp only [P,I.max,Q.val_max]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem P.zero : P 0 (I.exact Q.zero) := by simp [P,I.exact]

theorem P.abs (hx : P x a) : P |x| a.abs := by
  rw [← max_eq_right (abs_nonneg x), abs_eq_max_neg]
  exact P.zero.max (hx.max hx.neg)

theorem P.pow (hx : P x a) (n : Nat) : P (x^n) (a.pow n) := by
  simp only [I.pow, beq_iff_eq, ← Nat.odd_iff, P, Q.val_pow]
  split
  next h => exact ⟨h.pow_le_pow.mpr hx.1, h.pow_le_pow.mpr hx.2⟩
  next h =>
    rw [← (Nat.not_odd_iff_even.mp h).pow_abs x]
    have hl : 0 ≤ a.abs.l.val := by simp [I.abs,I.max,I.exact]
    exact ⟨pow_le_pow_left₀ hl hx.abs.1 _, pow_le_pow_left₀ (abs_nonneg x) hx.abs.2 _⟩

private theorem P.scale (hx : P x a) (q : Q) : P (x*q.val) (a.scale q) := by
  simp only [I.scale,Q.ble_spec,Q.val_zero]
  split
  next h =>
    simp only [P,Q.val_mul]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 h, mul_le_mul_of_nonneg_right hx.2 h⟩
  next h =>
    simp only [P,Q.val_mul]
    have h' := (not_le.mp h).le
    exact ⟨mul_le_mul_of_nonpos_right hx.2 h', mul_le_mul_of_nonpos_right hx.1 h'⟩

theorem P.mul (hx : P x a) (hy : P y b) : P (x*y) (a.mul b) := by
  simp only [P,I.mul,I.hull,Q.val_min,Q.val_max]
  have hl := hx.scale b.l
  have hu := hx.scale b.u
  rcases le_total 0 x with h|h
  · exact ⟨(min_le_left ..).trans (hl.1.trans (mul_le_mul_of_nonneg_left hy.1 h)),
      (mul_le_mul_of_nonneg_left hy.2 h).trans (hu.2.trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans (hu.1.trans (mul_le_mul_of_nonpos_left hy.2 h)),
      (mul_le_mul_of_nonpos_left hy.1 h).trans (hl.2.trans (le_max_left ..))⟩

theorem P.inv (hx : P x a) (h : a.away = true) : P x⁻¹ a.inv := by
  simp only [P,I.inv,Q.val_inv]
  simp only [I.away,Bool.or_eq_true,Q.lt_spec,Q.val_zero] at h
  rcases h with h|h
  · exact ⟨inv_anti₀ (h.trans_le hx.1) hx.2, inv_anti₀ h hx.1⟩
  · have hx' := hx.2.trans_lt h
    exact ⟨(inv_le_inv_of_neg h hx').mpr hx.2,
      (inv_le_inv_of_neg hx' (hx.1.trans_lt hx')).mpr hx.1⟩

theorem P.div (hx : P x a) (hy : P y b) (h : b.away = true) : P (x/y) (a.div b) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv h)

theorem P.one : P 1 (I.exact Q.one) := by simp [P,I.exact]

theorem P.natCast (n : Nat) : P n (I.exact (Q.nat n)) := by simp [P,I.exact]

theorem P.sci (n : Nat) (s : Bool) (e : Nat) :
    P (OfScientific.ofScientific n s e) (I.exact (Q.sci n s e)) := by
  rw [NNRatCast.ofScientific_eq_ite]
  simp only [P,I.exact,Q.sci]
  split
  · rw [Q.val_mk _ _ (by positivity), NNRat.cast_divNat]
    simp
  · simp

theorem P.le (hx : P x a) (hy : P y b) (h : a.u.ble b.l = true) : x ≤ y :=
  hx.2.trans (((Q.ble_spec ..).mp h).trans hy.1)

theorem P.lt (hx : P x a) (hy : P y b) (h : a.u.lt b.l = true) : x < y :=
  hx.2.trans_lt (((Q.lt_spec ..).mp h).trans_le hy.1)

end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Exp
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Elementary transcendental bounds for `beal_num`.

Compute exp from below by flooring a tangent, then repeatedly
squaring and flooring; this is simple and runs on natural number
primitives. For log we verify guesses using exp.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

open Real

namespace Q

theorem step_le {d n : Nat} (hd : 0 < d) :
    (step d n : ℝ) / d ≤ ((n : ℝ) / d)^2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have : (step d n : ℝ) * d ≤ (n : ℝ) * n := by
    exact_mod_cast Nat.div_mul_le_self (n*n) d
  field_simp
  simpa only [sq] using this

theorem sqs_le {d n : Nat} {x : ℝ} (hd : 0 < d)
    (h : (n : ℝ) / d ≤ exp x) (k : Nat) :
    (sqs d n k : ℝ) / d ≤ exp (x * 2^k) := by
  induction k with
  | zero => simpa [sqs]
  | succ k ih =>
    rw [sqs, pow_succ, ← mul_assoc, mul_two, exp_add, ← sq]
    exact (step_le hd).trans (pow_le_pow_left₀ (by positivity) ih _)

theorem floorScaled_le (a : Q) {d : Nat} (hd : 0 < d) :
    (a.floorScaled d : ℝ) / d ≤ Max.max a.val 0 := by
  by_cases hn : 0 ≤ a.n
  · apply le_max_of_le_left
    rw [val, div_le_div_iff₀ (by positivity) a.pos]
    have h : (a.floorScaled d : ℝ) * a.den ≤ (a.n.toNat : ℝ) * d := by
      exact_mod_cast Nat.div_mul_le_self (a.n.toNat * d) a.den
    rwa [← Int.cast_natCast (R:=ℝ) a.n.toNat, Int.toNat_of_nonneg hn] at h
  · simp [floorScaled, Int.toNat_of_nonpos (not_le.mp hn).le]

theorem expLower_le (a : Q) (k prec : Nat) :
    (a.expLower k prec).val ≤ exp a.val := by
  have hd := Nat.succ_pos prec
  rw [expLower, val_mk _ _ hd, Int.cast_natCast]
  have hl : ((a.tangent k).floorScaled (prec+1) : ℝ) / (prec+1 : Nat) ≤
      exp (a.val / 2^k) := by
    refine (floorScaled_le _ hd).trans (max_le ?_ (exp_pos _).le)
    simpa [tangent,div_eq_mul_inv] using add_one_le_exp (a.val / 2^k)
  simpa only [div_mul_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] using sqs_le hd hl k

end Q

variable {a : I} {x : ℝ}

theorem P.exp (hx : P x a) (k p : Nat) (h : a.expOK k p = true) :
    P (Real.exp x) (a.exp k p) := by
  simp only [P,I.exp,Q.val_inv]
  refine ⟨(Q.expLower_le ..).trans (exp_le_exp.mpr hx.1), ?_⟩
  simp only [I.expOK,Q.lt_spec,Q.val_zero] at h
  have hh := inv_anti₀ h (Q.expLower_le ..)
  rw [Q.val_neg, exp_neg, inv_inv] at hh
  exact (exp_le_exp.mpr hx.2).trans hh

theorem P.log (hx : P x a) (k p : Nat) (b : I) (h : a.logOK k p b = true) :
    P (Real.log x) b := by
  simp only [I.logOK,Bool.and_eq_true,Q.lt_spec,Q.ble_spec,Q.val_zero,Q.val_one,Q.val_mul] at h
  rcases h with ⟨⟨ha,h₁⟩,h₂⟩
  have hp := ha.trans_le hx.1
  rw [P, le_log_iff_exp_le hp, log_le_iff_le_exp hp]
  refine ⟨?_, hx.2.trans (h₂.trans (Q.expLower_le ..))⟩
  have hh := h₁.trans (mul_le_mul (Q.expLower_le ..) hx.1 ha.le (exp_pos _).le)
  rw [Q.val_neg, exp_neg, ← div_eq_inv_mul, one_le_div (exp_pos _)] at hh
  exact hh

theorem P.sqrt (hx : P x a) (b : I) (h : a.sqrtOK b = true) :
    P (Real.sqrt x) b := by
  simp only [I.sqrtOK,Bool.and_eq_true,Q.ble_spec,Q.val_pow,Q.val_max,Q.val_zero] at h
  rcases h with ⟨⟨hl,h₀⟩,hu⟩
  refine ⟨?_, (Real.sqrt_le_iff).mpr ⟨h₀,hx.2.trans hu⟩⟩
  rcases le_max_iff.mp hl with h|h
  · exact le_trans (by nlinarith only [h] : b.l.val ≤ 0) (sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (h.trans hx.1)

end OAI.NumberTheory.Beal.Numerics
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeTwelveLocal
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

/-! ## Packet -/

variable {K : Type*} [Field K]

theorem rot_pow (i u : K) (hi : square.Root i) (j : Fin 4) : rot i u j ^ 4 = u ^ 4 := by
  simp [Root, e] at hi
  have h : i^4 = 1 := by linear_combination (i^2 - 1)*hi
  fin_cases j <;> simp [rot, mul_pow, h, (show Even (4:ℕ) from ⟨2, rfl⟩).neg_pow]

-- q852 port: named copy of Lean's auxiliary `q._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `q._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

theorem es (p : Nat.Primes) : 0 ≤ e₂ p ∧ 0 ≤ e₃ p ∧ e₂ p + e₃ p ≤ 1 := by
  unfold e₂ e₃
  split_ifs <;> try norm_num
  omega

theorem vd_hex (p : Nat.Primes) : hex.vd p.val = e₃ p / 2 := rfl
theorem wild_hex (p : Nat.Primes) : hex.wild p.val = e₃ p := rfl
theorem vd_square (p : Nat.Primes) : square.vd p.val = e₂ p := rfl

variable {p : Nat.Primes}

variable {i u v : PadicAlgCl p.val} {m : ℝ}

theorem Packet.to_fin (h : Packet p i u v m) :
    ∃ g : Fin 4 → ℝ, (∀ j, Point p i (rot i u j) v (g j)) ∧
      4 * (rate * m - fee p) ≤ ∑ j, g j := by
  obtain ⟨g₀, g₁, g₂, g₃, h₀, h₁, h₂, h₃, h⟩ := h
  refine ⟨![g₀,g₁,g₂,g₃], fun j ↦ ?_, ?_⟩
  · fin_cases j <;> assumption
  · simpa [Fin.sum_univ_succ, add_assoc] using h

theorem Packet.of_rot (hi : square.Root i) (h : Packet p i (i*u) v m) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  have he : i*(i*u) = -u := by
    simp [Root, e] at hi
    linear_combination u*hi
  rw [he] at h₁
  rw [he, neg_neg] at h₃
  exact ⟨_, _, _, _, h₃, h₀, h₁, h₂, by linarith⟩

theorem Packet.of_neg (h : Packet p i (-u) v m) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  rw [mul_neg] at h₁ h₃
  rw [neg_neg] at h₂ h₃
  exact ⟨_, _, _, _, h₂, h₃, h₀, h₁, by linarith⟩

theorem Point.scale {g : ℝ} (h : Point p i u 1 g) (hv : VExact p.val v 0) :
    Point p i (u*v) v g := by
  have hnv : ‖v‖ = 1 := by simpa [VExact] using hv
  rw [Point, show A i (u*v) v = A i u 1 * v by unfold A; ring,
    show B (u*v) v = B u 1 * v by unfold B; ring, Good,
    mul_div_mul_right _ _ hv.ne]
  simpa only [Point, Good, padMin, padVal, norm_mul, hnv, mul_one] using h

theorem Packet.scale (h : Packet p i (u/v) 1 m) (hv : VExact p.val v 0) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  rw [← div_mul_cancel₀ u hv.ne]
  refine ⟨_, _, _, _, h₀.scale hv, ?_, ?_, ?_, h⟩
  · rw [← mul_assoc]; exact h₁.scale hv
  · rw [← neg_mul]; exact h₂.scale hv
  · rw [← mul_assoc, ← neg_mul]; exact h₃.scale hv

/-- Inactive estimate. -/
theorem Good.inactive {a b : PadicAlgCl p.val} {r D c : ℝ}
    (h : JExact (a/b) r (r - D)) (hD : 0 ≤ D) (hD' : D ≤ e₂ p + |r|/3)
    (hc : min (padVal a) (padVal b) = c) (hc' : c ≤ e₂ p) :
    Good p a b (-fee p + 2/3 * c) := by
  rw [Good, padMin, hc, show (hex.n : ℝ) = 3 by norm_num [n], add_sub_cancel_right]
  refine ⟨.inactive h hD ?_, by unfold cap; gcongr⟩
  rw [vd_hex, wild_hex, show (hex.n : ℝ) = 3 by norm_num [n], fee]
  exact le_min (by linarith [(es p).1]) (by linarith)

/-! ## The marked shell -/

theorem val_two (p : Nat.Primes) : VExact p.val (2 : PadicAlgCl p.val) (e₂ p) :=
  VExact.two

private theorem near {j : PadicAlgCl p.val} (b : Bool)
    (hi : square.Root i) (hj : square.Root j) (hij : i = ε b * j)
    {r : ℝ} (hr : 1 ≤ r) (hu : JExact (u - 1) r (r - 1)) :
    JBound (A i (j*u) 1 / B (j*u) 1 - ε b) r (r - 1) ∧
    min (padVal (A i (j*u) 1)) (padVal (B (j*u) 1)) = e₂ p / 2 := by
  have es := es p
  have hjs := hj
  simp [Root, e] at hjs
  have hv : VExact p.val (1 - j) (e₂ p / 2) := by
    have h := ((val_two p).mul hj.padicUnit).neg
    rw [show -(2*j) = (1-j)^2 by linear_combination -hjs, add_zero] at h
    exact_mod_cast h.of_pow (by decide)
  have hdiv := hu.div_loss (JExact.two_of (val_two p))
  let D := 1 + (1-j) * ((u-1)/2)
  have h₁ : JExact (1 : PadicAlgCl p.val) 0 (0 - 1) := JExact.one.mono (by norm_num)
  have hD : JExact D 0 (0 - 1) := by
    have h := ((h₁.bound.sub hj.loss.bound).exact hv).mul hdiv
    exact (h₁.add_of_lt h.bound (by linarith)).mono
      (le_min le_rfl (le_min (by linarith) (by linarith)))
  have hb : B (j*u) 1 = (j-1) * D := by
    unfold D B
    linear_combination (u-1)/2 * hjs
  have vb : VExact p.val (B (j*u) 1) (e₂ p / 2) := by
    rw [hb]; simpa using hv.neg.mul hD.val
  have eq : A i (j*u) 1 / B (j*u) 1 - ε b = i * (u-1) / D := by
    rw [sub_eq_iff_eq_add, div_eq_iff vb.ne, add_mul]
    have he : i * (u-1) / D * B (j*u) 1 = i * (u-1) * (j-1) := by
      rw [hb, mul_comm _ D, ← mul_assoc, div_mul_cancel₀ _ hD.val.ne]
    rw [he, hij]
    unfold A B
    linear_combination (ε b : PadicAlgCl p.val)*hjs
  have hjt : JExact (A i (j*u) 1 / B (j*u) 1 - ε b) r (r - 1) := by
    rw [eq]
    simpa only [zero_add, sub_zero] using (hi.loss.mul_loss hu).div_loss hD
  have va := (exact_eps p.val b).val.add_of_lt hjt.val.bound (by linarith)
  rw [add_sub_cancel] at va
  have va' := va.mul vb
  rw [div_mul_cancel₀ _ vb.ne, zero_add] at va'
  exact ⟨hjt.bound, by rw [va'.padVal, vb.padVal, min_self]⟩

private theorem trunc_nonneg (p : Nat.Primes) (hm : 3 ≤ m) : 0 ≤ truncation p m := by
  unfold truncation
  linarith [es p]

private theorem active {j : PadicAlgCl p.val} (b : Bool)
    (hi : square.Root i) (hj : square.Root j) (hij : i = ε b * j) (hm : 3 ≤ m)
    (hu : JExact (u - 1) (m - 2*e₂ p) (m - 2*e₂ p - 1)) :
    Point p i (j*u) 1 (activeGain p m b) := by
  have hes := es p
  obtain ⟨hn, hv⟩ := near b hi hj hij (by linarith) hu
  have hdepth : m - 2*e₂ p - 3/2 * e₃ p ≤ hex.depth p.val b (m - 2*e₂ p) := by
    have h := hex.vf_le p.val b
    rw [vd_hex] at h
    rw [depth, vd_hex, wild_hex]
    linarith
  rw [Point, Good, padMin, hv, show (hex.n : ℝ) = 3 by norm_num [n]]
  constructor
  · refine Local.scaled b (truncation p m) (2/3) (coef b) hn
      (by rw [vd_hex, wild_hex]; linarith)
      (trunc_nonneg p hm) (by norm_num) (by norm_num)
      (by unfold truncation; linarith) (by unfold truncation; linarith)
      le_rfl ?_
    unfold activeGain
    linarith
  · unfold cap
    linarith

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem avg (p : Nat.Primes) (hm : 3 ≤ m) :
    4 * (rate * m - fee p) ≤
      inactiveGain p + activeGain p m true + inactiveGain p + activeGain p m false := by
  have hc : 4 * rate ≤ coef true + coef false := by
    simp only [rate, coef, score, q, weightLog]; exact (@OAI.NumberTheory.Beal.Numerics.P.le (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3)
    (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))))
    (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8004)) (nat_lit 10000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8004)) (nat_lit 10000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 39187426212395045707053923799278780349108759281826745486842796242102966072852022051515035379390010440977378841993076570618344553454060404950094542113199967486554892446218013341733058494576043470934041011115894098753813064187904)) (nat_lit 48952226092045010727275022828380099042111200276299268441948802954899129508202873043360392944237827470052719684766670329932258477409883547608496425658272792258212368626298284532790800100512240964923150931207895992351908444504064)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 55419389624064000835664347678579377431834904870572326581402275386120418864992676197162616205562627477371580299850160181262295060954711807940531870067655805539566780942135947388418420140775379654940496847023310219818299310473216)) (nat_lit 69228902047724147667696087757284485458403762016222602835572268516603351139687860690787280028505549741613646518660680870610118892476922119061528244435163937624032859281318315538935886910966048914872421116365699936677129881649152))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 2001) Bool.true (nat_lit 4))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7)
    (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 121648732837849404873915930278514386412999208178741572961708058426146587119743786960508478020335478123695780371904)) (nat_lit 221251499637957280733012188062329862675008301567554998379592467846106347837997032241828155239832289975232530219008)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 126102858568406869313952475006347935485901471215702787712053800378492174020525420592429705787344117672923463942144)) (nat_lit 229352545776887807076195753166093596563319245227790680791470705544832810476002093746240065002423552153620234371072))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 55468377222507274570136741937281442380151898655268910186746098007502609974656367759553793134074496218012566667584)) (nat_lit 221251499637957280733012188062329862675008301567554998379592467846106347837997032241828155239832289975232530219008)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 75673377160009542859252674299941912411533837629238404524986802964009313967789493066627887742265185506891290116096)) (nat_lit 301844925301458963854826716681552254732722718508333231622879514328151921801809989564580178442224517142291484246016))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15206091604731175609239491284814298301624901022342696620213507303268323389967973370063559752541934765461972546488)) (nat_lit 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 15762857321050858664244059375793491935737683901962848464006725047311521752565677574053713223418014709115432992768)) (nat_lit 9971849816386426394617206659395373763622575879469160034411769806297078716347917119401741956627110963200879755264))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real
    (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7603045802365587804619745642407149150812450511171348310106753651634161694983986685031779876270967382730986273244)) (nat_lit 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7881428660525429332122029687896745967868841950981424232003362523655760876282838787026856611709007354557716496384)) (nat_lit 9971849816386426394617206659395373763622575879469160034411769806297078716347917119401741956627110963200879755264))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 17222676221407208706055058166856273614943246231499826500523817471030089861853422869459090973654979990349791934940)) (nat_lit 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 17853278476911855726739236347292119731491417830450584266415132329952839592630755906428598568336118317758596251648)) (nat_lit 9971849816386426394617206659395373763622575879469160034411769806297078716347917119401741956627110963200879755264))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.mul
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 14410443000789907404389837093863523414970034120972305674136041530192302283491734595)) (nat_lit 7588550360256754183279148073529370729071901715047420004889892225542594864082845696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 14938076322249211904627079713211983555019767785612473930007350725193542247714390016)) (nat_lit 7866402472882576686587794866992851065212792666290319840876474236708852043574411264))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348852)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348853)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.mul (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real
    (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5774866010870269714057106601511910858868042616211791)) (nat_lit 5986310706507378352962293074805895248510699696029696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5986310706507378352962293074805895248510699696029696)) (nat_lit 6205497375590955216340613651380927963427501490332889))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2495372701923219187664097444045))
    (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2495372701923219187664097444046)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 339635044167191787579)) (nat_lit 9444732965739290427392)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 339635044167191787578)) (nat_lit 9444732965739290427392))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 339635044167191787579)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 339635044167191787578)) (nat_lit 4722366482869645213696))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.neg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787579)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787580)) (nat_lit 4722366482869645213696))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787579)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787580)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true))
    (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787579)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 339635044167191787580)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 5986310706507378352962293074805895248510699696029695) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OAI.NumberTheory.Beal.Numerics.P.div
    (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2495372701923219187664097444045)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2495372701923219187664097444046)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8))
    (nat_lit 9)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 9))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real
    (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) OAI.NumberTheory.Beal.Numerics.P.one) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348852)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348853)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) OAI.NumberTheory.Beal.Numerics.P.one)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6933547152813409321267092742160180297518987331908613773343262250937826246832045969944224141759312027251570833448)) (nat_lit 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9459172145001192857406584287492739051441729703654800565623350370501164245973686633328485967783148188361411264512)) (nat_lit 13123692404411259298035944203545750205770552978623183983603457144702257469643912589764355584444544223577890619392))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat
    (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3466773576406704660633546371080090148759493665954306886671631125468913123416022984972112070879656013625785416724)) (nat_lit 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4729586072500596428703292143746369525720864851827400282811675185250582122986843316664242983891574094180705632256)) (nat_lit 13123692404411259298035944203545750205770552978623183983603457144702257469643912589764355584444544223577890619392))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 13086403995448325562068858895529214612890289386282785077088694944864841290285459169399423168263668621244591078420)) (nat_lit 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 17853278476911855726739236347292119731491417830450584266415132329952839592630755906428598568336118317758596251648)) (nat_lit 13123692404411259298035944203545750205770552978623183983603457144702257469643912589764355584444544223577890619392))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))))
    (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 10949568838048392096755493029683831879298875186328615041548322936700338289638500585)) (nat_lit 7588550360256754183279148073529370729071901715047420004889892225542594864082845696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 14938076322249211904627079713211983555019767785612473930007350725193542247714390016)) (nat_lit 10352767869985982954005421091601408654590632084543399838287222889029400056028987392))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348852)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348853)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.mul
    (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (Real.sqrt (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4387949274915688488834103708264672691702625983158413)) (nat_lit 5986310706507378352962293074805895248510699696029696))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5986310706507378352962293074805895248510699696029696)) (nat_lit 8166893833460148768365427536405800750177457479980392))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2495372701923219187664097444045)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2495372701923219187664097444046)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 2933659969004688061326)) (nat_lit 9444732965739290427392)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 2933659969004688061324)) (nat_lit 9444732965739290427392))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@Neg.neg Real Real.instNeg
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 2933659969004688061326)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 2933659969004688061324)) (nat_lit 4722366482869645213696))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.neg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 2933659969004688061325)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061327)) (nat_lit 4722366482869645213696))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061325)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061327)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_3)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 12)) (nat_lit 72) (nat_lit 1532495540865888858358347027150309183618739122183602175) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061325)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061327)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 5986310706507378352962293074805895248510699696029695) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2495372701923219187664097444045)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2495372701923219187664097444046)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 9)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 9))) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.natCast
    (nat_lit 3)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 3))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) OAI.NumberTheory.Beal.Numerics.P.one) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.natCast
    (nat_lit 3)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348852)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1195152447462104318266281348853)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) OAI.NumberTheory.Beal.Numerics.P.one)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)))
    (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 29) (instOfNatNat (nat_lit 29))))))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))
  have hh := mul_le_mul_of_nonneg_left hc (trunc_nonneg p hm)
  unfold activeGain inactiveGain fee
  rw [show hex.vf p.val false = 0 from rfl, show hex.vf p.val true = e₃ p / 2 from rfl]
  unfold truncation rate at hh ⊢
  linarith [es p]

private theorem inactive (hi : square.Root i) {a b : ℝ}
    (ha : JExact (u + 1) a (a - 1)) (hb : JExact (u - 1) b (b - 1))
    (hle : 1 ≤ e₂ p + |a - b| / 3) (he : min a b = e₂ p) :
    Point p i u 1 (inactiveGain p) := by
  have ha' : JExact (A i u 1) a (a - 1) := by
    simpa only [A, zero_add] using hi.loss.mul_loss ha
  exact Good.inactive (ha'.div_loss hb) (by norm_num) hle
    (by rw [ha'.padVal, B, hb.padVal, he]) le_rfl

private theorem packet_near (hi : square.Root i) (hm : 3 ≤ m)
    (hu : JExact (u - 1) (m - 2*e₂ p) (m - 2*e₂ p - 1))
    (hv : JExact (u + 1) (e₂ p) (e₂ p - 1)) :
    Packet p i u 1 m := by
  have h : e₂ p ≤ m - 2*e₂ p := by linarith [es p]
  refine ⟨_, _, _, _, ?_, active true hi hi (by simp [ε]) hm hu, ?_, ?_, avg p hm⟩
  · exact inactive hi hv hu (by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith)
      (min_eq_left h)
  · refine inactive hi (a := m - 2*e₂ p) (b := e₂ p) ?_ ?_
      (by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) (min_eq_right h)
    · rw [show -u+1 = -(u-1) by ring]; exact hu.neg
    · rw [show -u-1 = -(u+1) by ring]; exact hv.neg
  · rw [← neg_mul]
    exact active false hi (by simpa [Root, e] using hi) (by simp [ε]) hm hu

private theorem packet_sq (hi : square.Root i) (hm : 3 ≤ m)
    (hu : JExact (u^2 - 1) (m - e₂ p) (m - e₂ p - 1)) :
    Packet p i u 1 m := by
  have hes := es p
  have h := hu.peel_sq_one (val_two p) (by linarith) (by linarith)
  rw [show m - e₂ p - e₂ p = m - 2*e₂ p by ring] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact packet_near hi hm ha hb
  · refine Packet.of_neg (packet_near hi hm ?_ ?_)
    · rw [show -u-1 = -(u+1) by ring]; exact ha.neg
    · rw [show -u+1 = -(u-1) by ring]; exact hb.neg

theorem packet_marked (hi : square.Root i) (hm : 3 ≤ m)
    (h : JExact (u^4 - v^4) m (m - 1)) (hv : JExact (v^4) 0 (0 - 1)) :
    Packet p i u v m := by
  apply Packet.scale _ (by simpa using hv.val.of_pow (by decide))
  have hu := h.div_loss hv
  rw [sub_zero, sub_div, div_self hv.val.ne, ← div_pow,
    show (u/v)^4 = ((u/v)^2)^2 by ring] at hu
  have hes := es p
  rcases hu.peel_sq_one (val_two p) (by linarith) (by linarith) with h₁|h₁
  · exact packet_sq hi hm h₁.1
  · refine Packet.of_rot hi (packet_sq hi hm ?_)
    rw [mul_pow, show i^2 = -1 by simp [Root,e] at hi; linear_combination hi,
      neg_one_mul, show -(u/v)^2 - 1 = -((u/v)^2+1) by ring]
    exact h₁.1.neg

/-! ## The unmarked shell -/

private theorem unit_factors {a b : PadicAlgCl p.val}
    (h : VExact p.val (a*b) 0) (ha : VBound p.val a 0) (hb : VBound p.val b 0) :
    VExact p.val a 0 ∧ VExact p.val b 0 := by
  simp [VExact, VBound] at *
  exact ⟨ha.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hb),
    hb.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) ha)⟩

private theorem unmarked (hi : square.Root i)
    (h : VExact p.val (u^4 - v^4) 0)
    (hu : JBound u 0 (-2*e₂ p))
    (hv : JBound v 0 (-2*e₂ p)) :
    Point p i u v (-fee p) := by
  have hes := es p
  rw [show u^4 - v^4 = (u+v)*(u-v)*(u^2+v^2) by ring] at h
  have hplus := (hu.add hv).val
  have hminus := (hu.sub hv).val
  have hprod := (unit_factors h (by simpa only [add_zero] using hplus.mul hminus)
    (by simpa only [mul_zero] using (hu.val.pow 2).add (hv.val.pow 2))).1
  obtain ⟨ha, hb⟩ := unit_factors hprod hplus hminus
  have hj : JExact ((u+v)/(u-v)) 0 (0 - e₂ p) := by
    have hx := hv.div ((hu.sub hv).exact hb)
    simp only [neg_zero, mul_zero, sub_zero, zero_add, min_self] at hx
    have htwo : JBound (2 : PadicAlgCl p.val) (e₂ p) 0 :=
      (show JBound (2 : PadicAlgCl p.val) 0 0 by simpa using JBound.natCast (p:=p.val) 2).tighten
        (val_two p).bound
    have hh := JExact.one.bound.add_min (htwo.mul hx)
    rw [show 1 + 2 * (v/(u-v)) = (u+v)/(u-v) by field_simp [hb.ne]; ring] at hh
    exact (hh.exact (by simpa using ha.div hb : VExact p.val _ 0)).mono
      (le_min (by linarith) (le_min (by linarith) (by linarith)))
  have hi' : JExact i 0 (0 - e₂ p) := by
    simpa only [zero_sub, vd_square] using hi.jet
  rw [Point, A, B, show -fee p = -fee p + 2/3*0 by ring]
  refine Good.inactive (r:=0) (D:=e₂ p) ?_ hes.1 (by simp) ?_ hes.1
  · rw [mul_div_assoc]
    simpa only [add_zero] using hi'.mul_loss hj
  · rw [(hi.padicUnit.mul ha).padVal, hb.padVal, add_zero, min_self]

theorem packet_unmarked (hi : square.Root i)
    (h : VExact p.val (u^4 - v^4) 0)
    (hu : JBound u 0 (-2*e₂ p))
    (hv : JBound v 0 (-2*e₂ p)) :
    Packet p i u v 0 := by
  have hiu : JBound (i*u) 0 (-2*e₂ p) :=
    (hi.jet.bound.mul hu).mono (by simp)
      (le_min (by linarith) (by rw [vd_square]; linarith [es p]))
  have h' : VExact p.val ((i*u)^4 - v^4) 0 := by
    have eq : (i*u)^4 = u^4 := rot_pow i u hi 1
    rwa [eq]
  have even : Even (4:ℕ) := ⟨2,rfl⟩
  exact ⟨_, _, _, _, unmarked hi h hu hv, unmarked hi h' hiu hv,
    unmarked hi (by rwa [even.neg_pow]) hu.neg hv,
    unmarked hi (by rwa [even.neg_pow]) hiu.neg hv, by linarith⟩

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeTwelveBound
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

variable {T N Q : ℕ} {X Y : ℤ}

/-! ## Local packet at all primes -/

private theorem signed (h : PrimitiveSum T N Q) :
    ∃ X Y : ℤ, X.natAbs = N ∧ Y.natAbs = Q ∧ X - Y = T := by
  rcases h.eqn with h|h|h
  · exact ⟨N, -(Q:ℤ), by omega⟩
  · exact ⟨N, Q, by omega⟩
  · exact ⟨-(N:ℤ), -(Q:ℤ), by omega⟩

private theorem int_exact (p : Nat.Primes) (hx : X.natAbs = N) (hn : 0 < N) :
    JExact (X : PadicAlgCl p.val) (N.factorization p.val)
      ((N.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property, ← hx]
  exact JExact.intCast (by omega)

private theorem input_bound (p : Nat.Primes) (hx : X.natAbs = N)
    (hn : 0 < N) (fn : Full 4 N)
    {u : PadicAlgCl p.val} (hu : u^4 = X) :
    JBound u 0 (-2 * e₂ p) := by
  have h4 : VExact p.val ((4:ℕ) : PadicAlgCl p.val) (2 * e₂ p) := by
    rw [Nat.cast_ofNat, show (4:PadicAlgCl p.val) = 2*2 by norm_num, two_mul (e₂ p)]
    exact (val_two p).mul (val_two p)
  have he := int_exact p hx hn
  by_cases hd : p.val ∣ N
  · have hm : (4:ℝ) ≤ N.factorization p.val := by exact_mod_cast fn _ p.property hd
    rw [← hu] at he
    exact (he.of_pow h4).bound.mono (by positivity) (by push_cast <;> linarith)
  · have hm := he.val
    rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero] at hm
    have hj : JExact (u^4) 0 (0 - 0) := by
      rw [hu, sub_self]
      exact (JBound.intCast X).exact hm
    exact (hj.of_pow h4).bound.mono (by positivity) (by linarith)

private theorem packet (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (hx : X.natAbs = N) (hy : Y.natAbs = Q) (hdiff : X - Y = T)
    (p : Nat.Primes) {i u v : PadicAlgCl p.val}
    (hi : square.Root i) (hu : u^4 = X) (hv : v^4 = Y) :
    Packet p i u v (T.factorization p.val) := by
  have ht : JExact (u^4 - v^4) (T.factorization p.val) ((T.factorization p.val : ℝ)-1) := by
    rw [hu, hv, ← Int.cast_sub]
    exact int_exact p (by omega) h.a_pos
  by_cases hp : p.val ∣ T
  · refine packet_marked hi (by exact_mod_cast fT _ p.property hp) ht ?_
    have hnv : ¬ p.val ∣ Q := by
      intro hd
      have := Nat.dvd_gcd hp hd
      rw [h.ac.gcd_eq_one] at this
      exact p.property.not_dvd_one this
    have he := int_exact p hy h.c_pos
    rwa [← hv, Nat.factorization_eq_zero_of_not_dvd hnv, Nat.cast_zero] at he
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at ht ⊢
    exact packet_unmarked hi ht.val (input_bound p hx h.b_pos fN hu)
      (input_bound p hy h.c_pos fQ hv)

/-! ## Archimedean estimate -/

private theorem arch (hn : 0 < N)
    (hx : X.natAbs = N) (hy : Y.natAbs = Q) (hne : X ≠ Y)
    {i u v : ℂ} (hi : square.Root i) (hu : u^4 = X) (hv : v^4 = Y) :
    log (‖A i u v‖ ^ ((2:ℝ)/hex.n) + ‖B u v‖ ^ ((2:ℝ)/hex.n)) ≤ upper N Q := by
  have hs {Z : ℤ} {z : ℂ} (hz : z^4 = Z) : ‖z‖^2 = sqrt Z.natAbs := by
    rw [← Real.sqrt_sq (sq_nonneg ‖z‖), ← pow_mul, ← norm_pow,
      show 2*2 = (4:ℕ) by decide, hz]
    simp
  have hh : 1/2 * ‖u+v‖^2 + 1/2 * ‖u-v‖^2 = sqrt N + sqrt Q := by
    rw [← mul_add, parallelogram_law_with_norm ℂ, hs hu, hs hv, hx, hy]
    ring
  have h := (concaveOn_rpow (p := (1:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (sq_nonneg ‖u+v‖)) (Set.mem_Ici.mpr (sq_nonneg ‖u-v‖))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, hh, ← rpow_natCast_mul (norm_nonneg _)] at h
  have hpos : 0 < ‖u-v‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    exact hne (Int.cast_injective (hu.symm.trans hv))
  rw [A, B, norm_mul, hi.norm, one_mul, upper,
    show log (sqrt N + sqrt Q) / 3 = 1/3 * log (sqrt N + sqrt Q) by ring,
    ← log_rpow (by positivity), ← log_mul (by norm_num) (by positivity)]
  apply log_le_log (by positivity)
  rw [show (2:ℝ) / hex.n = ((2:ℕ):ℝ) * (1/3) by norm_num [n]]
  linear_combination 2 * h

private theorem tall (h : PrimitiveSum T N Q) (hHt : 60 ≤ logHt T N Q) :
    9 + 2/3 * log 2 ≤ upper N Q := by
  have hn := h.b_pos
  have ht := h.a_pos
  have hh : logHt T N Q ≤ ((2:ℕ):ℝ) * log (sqrt N + sqrt Q) := by
    rw [logHt, ← log_pow (n := 2)]
    apply log_le_log (by positivity)
    calc
      _ ≤ (N:ℝ) + Q := by
        have hm : max T (max N Q) ≤ N+Q := by have := h.a_le; omega
        exact_mod_cast hm
      _ ≤ _ := by
        rw [add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  push_cast at hh
  unfold upper
  linarith [log_pos (show (1:ℝ) < 2 by norm_num)]

/-! ## Finite envelope -/

private theorem avoids {i r : Qbar} (hi : i^2 = -1) (hr : r^4 ≠ 1) :
    A i r 1 / B r 1 ≠ 0 ∧ A i r 1 / B r 1 ≠ 1 ∧ A i r 1 / B r 1 ≠ -1 := by
  have hb : r - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hr)
  have ha : i * (r+1) ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at hi)
    (by intro h; apply hr; rw [eq_neg_of_add_eq_zero_left h]; norm_num)
  have hs : ((i * (r+1)) / (r-1))^2 ≠ 1 := by
    rw [div_pow]
    intro he
    rw [div_eq_one_iff_eq (pow_ne_zero _ hb), mul_pow, hi] at he
    apply hr
    linear_combination -(r^2 - 1)/2 * he
  unfold A B
  exact ⟨div_ne_zero ha hb, fun h ↦ hs (by rw [h]; simp), fun h ↦ hs (by rw [h]; simp)⟩

private theorem inv_ratio {i : Qbar} (hi : i^2 = -1) (r : Qbar) :
    (A i r 1 / B r 1)⁻¹ = A (-i) (-r) 1 / B (-r) 1 := by
  have he : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by linear_combination -hi)
  unfold A B
  rw [mul_div_assoc, mul_inv, he, inv_div, mul_div_assoc,
    show -r+1 = -(r-1) by ring, show -r-1 = -(r+1) by ring, neg_div_neg_eq]

private theorem envelope (w : Qbar) (hne : X ≠ Y) (hy : Y ≠ 0) :
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      (∀ (i u v : Qbar), square.Root i → u^4 = X → v^4 = Y → A i u v / B u v ∈ R) := by
  classical
  have hy' : (Y:Qbar) ≠ 0 := by exact_mod_cast hy
  let S := Polynomial.nthRootsFinset 2 (-1:Qbar)
  let U := Polynomial.nthRootsFinset 4 ((X:Qbar) / Y)
  let R := (S ×ˢ U).image (fun x ↦ A x.1 x.2 1 / B x.2 1)
  have mem (t) : t ∈ R ↔ ∃ i r : Qbar, (i^2 = -1 ∧ r^4 = (X:Qbar)/Y) ∧
      A i r 1 / B r 1 = t := by
    simp only [R, S, U, Finset.mem_image, Finset.mem_product, Prod.exists,
      Polynomial.mem_nthRootsFinset (show 0 < 2 by decide),
      Polynomial.mem_nthRootsFinset (show 0 < 4 by decide)]
  refine ⟨R, Finset.card_image_le.trans ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_product]
    have card (n : ℕ) (a : Qbar) : (Polynomial.nthRootsFinset n a).card ≤ n :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
    exact Nat.mul_le_mul (card ..) (card ..)
  · intro t ht σ
    obtain ⟨i, r, ⟨hi,hr⟩, rfl⟩ := (mem t).mp ht
    have hi' : (σ i)^2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    have hr' : (σ r)^4 = (X:Qbar)/Y := by rw [← map_pow, hr]; simp
    rw [show σ (A i r 1 / B r 1) = A (σ i) (σ r) 1 / B (σ r) 1 by simp [A,B], inv_ratio hi']
    constructor
    · exact fun _ ↦ (mem _).mpr ⟨_, _, ⟨hi',hr'⟩, rfl⟩
    · exact fun _ ↦ (mem _).mpr ⟨-(σ i), -(σ r), ⟨by rwa [neg_sq],
        by rwa [(show Even (4:ℕ) from ⟨2,rfl⟩).neg_pow]⟩, rfl⟩
  · intro t ht
    obtain ⟨i, r, ⟨hi,hr⟩, rfl⟩ := (mem t).mp ht
    apply avoids hi
    rwa [hr, Ne, div_eq_one_iff_eq hy', Int.cast_inj]
  · intro i u v hi hu hv
    have hv' : v ≠ 0 := by rintro rfl; exact hy' (by rw [← hv]; norm_num)
    simp [Root, e] at hi
    refine (mem _).mpr ⟨i, u/v, ⟨by linear_combination hi, by rw [div_pow, hu, hv]⟩, ?_⟩
    rw [← mul_div_mul_right _ _ hv', A, B, mul_assoc, add_mul, sub_mul,
      div_mul_cancel₀ _ hv', one_mul]
    rfl

private theorem rot_map {K : Type} [Field K] (σ : Qbar →+* K) (i u : Qbar) (j : Fin 4) :
    σ (rot i u j) = rot (σ i) (σ u) j := by fin_cases j <;> simp [rot]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem cost :
    log 2 + hex.delta + max 0 (log 12 + budget q) + (log 2 + log 3/2) ≤ 4.39 := by
  simp only [delta, e, budget, q]; exact (@OAI.NumberTheory.Beal.Numerics.P.le (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real
    (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 439) Bool.true (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 609438862348624671486924017670197821481697447836157345750260915953170947232773537353514864311610784477336727779565382818901722455480589618089674049313078201442362248245805056)) (nat_lit 138881817233432721762489208580368295185742700911325007764244391849038969176031077756769463486537842645526036201132109492311557514381232368878260780452723214406297748032716800)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 609438862348624671488969886800132910150455691396674595220396317231947862726200594458574947934363706074138771587269072917121026633060314662470434834654256572100692577989165056))
    (nat_lit 138881817233432721762489208580368295185742700911325007764244391849038969176031077756769463486537842645526036201132109492311557514381232368878260780452723214406297748032716800))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 439)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 439)) (nat_lit 100))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real
    (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 156724695204682681649221245397881085266728121364938693868010133211260213767895464749505521133416081722509545873133866206901072560128)) (nat_lit 49821408566233392008049629871321035296123478698159204085094554964168976624632335413999540109683758043937498321962720431301879398400)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 156724695204682681649870764205929473518816305842488244889643720416192670982137949908819897691924340620154975127374653801333342076928)) (nat_lit 49821408566233392008049629871321035296123478698159204085094554964168976624632335413999540109683758043937498321962720431301879398400))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3463454377441035288079625206920982483173376)) (nat_lit 2787593149816327892691964784081045188247552)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3463454377441035288084347573403852128387072)) (nat_lit 2787593149816327892691964784081045188247552))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@Max.max Real Real.instMax
    (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1731727188720517644039812603460491241586688)) (nat_lit 1393796574908163946345982392040522594123776)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1731727188720517644042173786701926064193536)) (nat_lit 1393796574908163946345982392040522594123776))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 68032826445215973430319719134562294735984424408341798464516108275419754939915740253257728)) (nat_lit 35745107616953414904918099085552747882220285838559367191033348339195838847775836366438400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 68032826445215973430725171457486239904771408814923929628943854392711869018244837516771328)) (nat_lit 35745107616953414904918099085552747882220285838559367191033348339195838847775836366438400))) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0)
    (instOfNatNat (nat_lit 0)))))))) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068436)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068437)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat
    (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790215)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790216)) (nat_lit 1267650600228229401496703205376))) (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@OAI.NumberTheory.Beal.Numerics.P.pow (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 1)) (nat_lit 2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790215)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790216)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068436)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068437)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.max (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 68032826445215973430319719134562294735984424408341798464516108275419754939915740253257728)) (nat_lit 35745107616953414904918099085552747882220285838559367191033348339195838847775836366438400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 68032826445215973430725171457486239904771408814923929628943854392711869018244837516771328)) (nat_lit 35745107616953414904918099085552747882220285838559367191033348339195838847775836366438400))) OAI.NumberTheory.Beal.Numerics.P.zero (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)))))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061325)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061327)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 17610178494156622231884938399157436256867852234966107290891481776127)) (nat_lit 30277283854710191175651432959055249291682339927657869485614406041600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 17610178494156622231592798637056685093713734325594413755163138326527)) (nat_lit 30277283854710191175651432959055249291682339927657869485614406041600)))
    (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 12)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 12)) (nat_lit 72) (nat_lit 1532495540865888858358347027150309183618739122183602175) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061325)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2933659969004688061327)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real
    (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31)
    (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1286291025240936011465114827930794178219578496156214023246260994048)) (nat_lit 302772838547101911756514329590552492916823399276578694856144060416)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1286291025240936011468036225551801689851119675249930958603544428544)) (nat_lit 302772838547101911756514329590552492916823399276578694856144060416))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 483)) (nat_lit 100))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3198330518774122844098)) (nat_lit 1180591620717411303424))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3198330518774122844102)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 394761191358677554021153507333204515942825984)) (nat_lit 256458569783102166127660760135456157318774784)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 394761191358677554022759111937380195315482624)) (nat_lit 256458569783102166127660760135456157318774784))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422049)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422051)) (nat_lit 1180591620717411303424)))
    (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true))
    (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422049)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422051)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 197380595679338777010576753666602257971412992)) (nat_lit 256458569783102166127660760135456157318774784)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 197380595679338777011379555968690097657741312)) (nat_lit 256458569783102166127660760135456157318774784)))
    (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)))))
    (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 396592984327991232668152)) (nat_lit 217228858212003679830016)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 396592984327991232668648)) (nat_lit 217228858212003679830016))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1246766938254953744340)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1246766938254953744341)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 248)) (nat_lit 184)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 248)) (nat_lit 184))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422049)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422051)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real
    (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422049)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1599165259387061422051)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23)) (nat_lit 8))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 31) (@instOfNatAtLeastTwo Real (nat_lit 31) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_1)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 31)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 31)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1246766938254953744340)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1246766938254953744341)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 483) Bool.true (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 2361183241434822606848))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)))
    (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 439) Bool.true (nat_lit 2)) (@Eq.refl Bool Bool.true))

theorem via_global (hg : Global Shape.Local)
    (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (hHt : 60 ≤ logHt T N Q) :
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3 := by
  obtain ⟨X,Y,hx,hy,hdiff⟩ := signed h
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 4 by decide)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  have hne : X ≠ Y := by have := h.a_pos; omega
  obtain ⟨R, card, stable, avoid, mem⟩ := envelope w hne (by have := h.c_pos; omega)
  have gc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let g (p : Nat.Primes) := rate * T.factorization p.val - fee p
  have gs : HasPrimeSum g (rate * log T - (log 2 + log 3/2)) :=
    ((HasPrimeSum.factorization T).const_mul rate).sub
      (HasPrimeSum.two.add (HasPrimeSum.three.div_const 2))
  let a (j : Fin 4) := A i (rot i u j) v
  let b (j : Fin 4) := B (rot i u j) v
  have hpow (j) : rot i u j ^ 4 = X := (rot_pow i u hi j).trans hu
  have hmem (j) : a j / b j ∈ R := mem i _ v hi (hpow j) hv
  have hb : primeSum g ≤ upper N Q + hex.delta + max 0 (log 12 + budget q) := by
    refine (hg hex w R a b q (upper N Q) g cap hw stable avoid hmem (by norm_num [q])
      gs.fin gc.fin ?_ ?_ (by rw [gc.eq]; exact tall h hHt)).trans ?_
    · intro j σ
      simp only [a,b,A,B,map_mul,map_add,map_sub]
      exact arch h.b_pos hx hy hne (hi.map σ)
        (by rw [← map_pow, hpow, map_intCast]) (by rw [← map_pow, hv, map_intCast])
    · intro p σ
      have pkt := packet h fT fN fQ hx hy hdiff p (i:=σ i) (u:=σ u) (v:=σ v)
        (hi.map σ) (by rw [← map_pow, hu, map_intCast]) (by rw [← map_pow, hv, map_intCast])
      obtain ⟨d, hd, hsum⟩ := pkt.to_fin
      refine ⟨fun j ↦ d j - hex.padMin (σ (a j)) (σ (b j)), fun j ↦ ?_, ?_⟩
      · simp only [a,b,A,B,map_mul,map_add,map_sub,rot_map]
        exact hd j
      · simpa only [sub_add_cancel, Fintype.card_fin, Nat.cast_ofNat, g] using hsum
    · have hpos : 0 < R.card := Finset.card_pos.mpr ⟨_, hmem 0⟩
      have hn := hex.n_pos
      gcongr
      have hcard : (R.card : ℝ) ≤ 8 := by exact_mod_cast card
      norm_num [n]
      linarith
  rw [gs.eq, upper, rate] at hb
  linear_combination hb + cost

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeTwelveEstimate
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

private theorem bits (hg : Global Shape.Local) {T N Q k : ℕ}
    (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s)
    (ht : ((max T (max N Q) : ℕ) : ℝ) ≤ r * T)
    (hn : (N : ℝ) ≤ s^2 * ((max T (max N Q) : ℕ) : ℝ))
    (hk : 60 ≤ k * log 2)
    (hc : 4.39 + 0.2001 * log r + log (s + 1) / 3 < (0.2001 - 1/6) * (k * log 2)) :
    max T (max N Q) < 2^k := by
  by_contra! hm
  let M : ℝ := (max T (max N Q) : ℕ)
  have ht' := h.a_pos
  have hn' := h.b_pos
  have hp : 0 < M := by unfold M; positivity
  have ge : k * log 2 ≤ log M := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by unfold M; exact_mod_cast hm)
  have bd := via_global hg h fT fN fQ (hk.trans ge)
  have hi : sqrt N + sqrt Q ≤ (s + 1) * sqrt M := by
    have hh := sqrt_le_sqrt hn
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs] at hh
    rw [add_mul, one_mul]
    exact add_le_add hh (sqrt_le_sqrt (by unfold M; exact_mod_cast show Q ≤ max T (max N Q) by omega))
  have h₁ := log_le_log (by positivity) hi
  have h₂ := log_le_log hp ht
  rw [log_mul (by positivity) (by positivity), log_sqrt hp.le] at h₁
  rw [log_mul hr.ne' (by positivity)] at h₂
  linarith

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

namespace OAI.NumberTheory.Beal.Cyclic

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem degreeTwelve_of_global_q852_oai (hg : Global Shape.Local) : DegreeTwelve where
  bound := DegreeTwelve.via_global hg
  lt {T N Q} h fT fN fQ ht := by
    refine DegreeTwelve.bits hg h fT fN fQ 2 1 (by norm_num) (by norm_num) ?_ ?_
      (by push_cast; exact (@OAI.NumberTheory.Beal.Numerics.P.le (@OfNat.ofNat Real (nat_lit 60) (@instOfNatAtLeastTwo Real (nat_lit 60) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 59) (instOfNatNat (nat_lit 59))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 58) (instOfNatNat (nat_lit 58))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 206) (@instOfNatAtLeastTwo Real (nat_lit 206) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 205) (instOfNatNat (nat_lit 205))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 204) (instOfNatNat (nat_lit 204))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 60)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 60)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 168574693178351812218556)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 168574693178351812218762)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 60)) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 206) (@instOfNatAtLeastTwo Real (nat_lit 206) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 205) (instOfNatNat (nat_lit 205))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 204) (instOfNatNat (nat_lit 204))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 206)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 206)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 206)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))) (by push_cast; exact (@OAI.NumberTheory.Beal.Numerics.P.lt (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 439) Bool.true (nat_lit 2)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 206) (@instOfNatAtLeastTwo Real (nat_lit 206) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 205) (instOfNatNat (nat_lit 205))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 204) (instOfNatNat (nat_lit 204))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 19902360589265094608573963103805955082160386867200)) (nat_lit 4181389724724491839037947176121567782371328000000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 19902360589265094608575852404576589155469256294400)) (nat_lit 4181389724724491839037947176121567782371328000000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 338160834515773735310423336)) (nat_lit 70835497243044678205440000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 338160834515773735310836572)) (nat_lit 70835497243044678205440000))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 439) Bool.true (nat_lit 2)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5346543797983358911472782600)) (nat_lit 1180591620717411303424000000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5346543797983358911472982700)) (nat_lit 1180591620717411303424000000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 3541774862152233910272)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 3541774862152233910272))) (@OAI.NumberTheory.Beal.Numerics.P.add (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 439) Bool.true (nat_lit 2)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 439)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 439)) (nat_lit 100))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1637465830339232894414226)) (nat_lit 11805916207174113034240000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1637465830339232894416227)) (nat_lit 11805916207174113034240000))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 439) Bool.true (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 2001) Bool.true (nat_lit 4)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OAI.NumberTheory.Beal.Numerics.P.add (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) OAI.NumberTheory.Beal.Numerics.P.one OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 206) (@instOfNatAtLeastTwo Real (nat_lit 206) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 205) (instOfNatNat (nat_lit 205))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 204) (instOfNatNat (nat_lit 204))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2006)) (nat_lit 60000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2006)) (nat_lit 60000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 168574693178351812218556)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 168574693178351812218762)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 6)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 6))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 2001) Bool.true (nat_lit 4)) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1))) OAI.NumberTheory.Beal.Numerics.P.one (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 6)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 206) (@instOfNatAtLeastTwo Real (nat_lit 206) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 205) (instOfNatNat (nat_lit 205))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 204) (instOfNatNat (nat_lit 204))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 206)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 206)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 206)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)))) (@Eq.refl Bool Bool.true)))
    · exact_mod_cast show max T (max N Q) ≤ 2*T by omega
    · rw [one_pow, one_mul]
      exact_mod_cast show N ≤ max T (max N Q) by omega
  sharp {T N Q} h fT fN fQ hn := by
    refine DegreeTwelve.bits hg h fT fN fQ (256/255) (1/16) (by norm_num) (by norm_num) ?_ ?_
      (by push_cast; exact (@OAI.NumberTheory.Beal.Numerics.P.le (@OfNat.ofNat Real (nat_lit 60) (@instOfNatAtLeastTwo Real (nat_lit 60) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 59) (instOfNatNat (nat_lit 59))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 58) (instOfNatNat (nat_lit 58))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 191) (@instOfNatAtLeastTwo Real (nat_lit 191) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 190) (instOfNatNat (nat_lit 190))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 189) (instOfNatNat (nat_lit 189))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 60)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 60)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 156299836878957262785166)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 156299836878957262785357)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 60)) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real
    (nat_lit 191) (@instOfNatAtLeastTwo Real (nat_lit 191) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 190) (instOfNatNat (nat_lit 190))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 189) (instOfNatNat (nat_lit 189))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 191)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 191)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 191)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
    (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))) (by push_cast; exact (@OAI.NumberTheory.Beal.Numerics.P.lt (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 439) Bool.true (nat_lit 2)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 256) (@instOfNatAtLeastTwo Real (nat_lit 256) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 255) (instOfNatNat (nat_lit 255))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))))))) (@OfNat.ofNat Real (nat_lit 255) (@instOfNatAtLeastTwo Real (nat_lit 255) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 253) (instOfNatNat (nat_lit 253))))))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 191) (@instOfNatAtLeastTwo Real (nat_lit 191) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 190) (instOfNatNat (nat_lit 190))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 189) (instOfNatNat (nat_lit 189))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 18444074026018210432331617564230045530296051302400)) (nat_lit 4181389724724491839037947176121567782371328000000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 18444074026018210432333506865000679603604920729600)) (nat_lit 4181389724724491839037947176121567782371328000000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 313537472779188269147042996)) (nat_lit 70835497243044678205440000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 313537472779188269147426142)) (nat_lit 70835497243044678205440000))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfScientific.ofScientific Real
    (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 439) Bool.true (nat_lit 2)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 256) (@instOfNatAtLeastTwo Real (nat_lit 256) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 255) (instOfNatNat (nat_lit 255))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))))))) (@OfNat.ofNat Real (nat_lit 255) (@instOfNatAtLeastTwo Real (nat_lit 255) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 253) (instOfNatNat (nat_lit 253))))))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))))))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5183721820369682931466221700)) (nat_lit 1180591620717411303424000000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5183721820369682931466421800)) (nat_lit 1180591620717411303424000000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 71572920525644942383)) (nat_lit 3541774862152233910272)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 71572920525644942384)) (nat_lit 3541774862152233910272))) (@OAI.NumberTheory.Beal.Numerics.P.add (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 439) Bool.true (nat_lit 2)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 256) (@instOfNatAtLeastTwo Real (nat_lit 256) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 255) (instOfNatNat (nat_lit 255))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))))))) (@OfNat.ofNat Real (nat_lit 255) (@instOfNatAtLeastTwo Real (nat_lit 255) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 253) (instOfNatNat (nat_lit 253)))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 439)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 439)) (nat_lit 100))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9246054202473094348617)) (nat_lit 11805916207174113034240000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9246054202473094350618)) (nat_lit 11805916207174113034240000))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 439) Bool.true (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 256) (@instOfNatAtLeastTwo Real (nat_lit 256) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 255) (instOfNatNat (nat_lit 255))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))))))) (@OfNat.ofNat Real (nat_lit 255) (@instOfNatAtLeastTwo Real (nat_lit 255) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 253) (instOfNatNat (nat_lit 253))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4620716742865114617)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4620716742865114618)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 2001) Bool.true (nat_lit 4)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 256)) (nat_lit 255)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 256)) (nat_lit 255))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 256) (@instOfNatAtLeastTwo Real (nat_lit 256) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 255) (instOfNatNat (nat_lit 255))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))))))) (@OfNat.ofNat Real (nat_lit 255) (@instOfNatAtLeastTwo Real (nat_lit 255) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 253) (instOfNatNat (nat_lit 253)))))))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 256) (@instOfNatAtLeastTwo Real (nat_lit 256) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 255) (instOfNatNat (nat_lit 255))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))))))) (@OfNat.ofNat Real (nat_lit 255) (@instOfNatAtLeastTwo Real (nat_lit 255) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 254) (instOfNatNat (nat_lit 254))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 253) (instOfNatNat (nat_lit 253))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 256)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 256)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 255)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 255)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 256)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 255)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4620716742865114617)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4620716742865114618)) (nat_lit 1180591620717411303424)))
    (@Eq.refl Bool Bool.true)))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 71572920525644942383)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 71572920525644942384)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 17)) (nat_lit 16)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 17)) (nat_lit 16))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14)))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 16)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 16))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 16)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 16)) (nat_lit 1))) OAI.NumberTheory.Beal.Numerics.P.one (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 16)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 71572920525644942383)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 71572920525644942384)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true
    (nat_lit 4)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 191) (@instOfNatAtLeastTwo Real (nat_lit 191) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 190) (instOfNatNat (nat_lit 190))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 189) (instOfNatNat (nat_lit 189))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2006)) (nat_lit 60000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2006)) (nat_lit 60000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 156299836878957262785166)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 156299836878957262785357)) (nat_lit 1180591620717411303424)))
    (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2001) Bool.true (nat_lit 4)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2001)) (nat_lit 10000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 6)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 6))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 2001) Bool.true (nat_lit 4)) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1))
    (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1))) OAI.NumberTheory.Beal.Numerics.P.one (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 6)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 191) (@instOfNatAtLeastTwo Real (nat_lit 191) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 190) (instOfNatNat (nat_lit 190))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 189) (instOfNatNat (nat_lit 189))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 191)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 191)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 191)) (@OAI.NumberTheory.Beal.Numerics.P.log
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)))) (@Eq.refl Bool Bool.true)))
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      have := h.c_le
      exact_mod_cast show max T (max N Q) * 255 ≤ 256*T by omega
    · rw [show ((1:ℝ)/16)^2 = 1/256 by norm_num, one_div, le_inv_mul_iff₀ (by norm_num)]
      exact_mod_cast show 256*N ≤ max T (max N Q) by omega

end OAI.NumberTheory.Beal.Cyclic
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Cyclic.degreeTwelve_of_global_q852_oai := @OAI.NumberTheory.Beal.Cyclic.degreeTwelve_of_global_q852_oai
