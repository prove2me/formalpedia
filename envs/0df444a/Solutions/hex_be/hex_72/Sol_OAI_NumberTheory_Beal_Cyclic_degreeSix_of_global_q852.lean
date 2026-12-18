-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.degreeSix_of_global_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:53:08.158652+00:00
-- url     : https://prove2.me/submissions/fcee7282-04a1-456d-bbd6-135fab2cd371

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
import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_b1.hex_67.Def_OAIQ852BL001
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Theorems.hex_c7.hex_2d.Thm_OAI_NumberTheory_Beal_Cyclic_DegreeSix_local_estimate_q852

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

end Shape

end OAI.NumberTheory.Beal.Cyclic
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

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Shape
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

lemma exists_root (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ w : K, s.Root w := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((s.e:K)^2 - 4) (show 0 < 2 by decide)
  exact ⟨(d - s.e)/2, by unfold Root; linear_combination hd / 4⟩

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
-- module Solutions.OAIQ852BL.Beal_Cyclic_DegreeSixBound
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-! ## Constants -/

/-! ## Active primes -/

variable {s : Bool} {m M : ℝ}

/-! ## Inactive primes -/

/-! ## Local calculations -/

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

/-! ## Archimedean estimate -/

lemma arch (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y) :
    log (‖y+x‖ ^ ((2:ℝ)/hex.n) + ‖y-x‖ ^ ((2:ℝ)/hex.n)) ≤ log 2 + logHt A J C / 3 := by
  have hpx : ‖x‖^2 = A := by rw [← norm_pow, hx, ← hX]; simp
  have hpy : ‖y‖^2 = J := by rw [← norm_pow, hy, ← hY]; simp
  have hprod : ‖y+x‖ * ‖y-x‖ = C := by
    rw [← norm_mul, ← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]
    simp
  have hpos : 0 < ‖y+x‖ :=
    pos_of_mul_pos_left (hprod ▸ (by exact_mod_cast h.c_pos : (0:ℝ) < C)) (norm_nonneg _)
  have hs : (1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ 2 = (max A (max J C) : ℕ) := by
    have he : (A:ℝ) + J + C = 2 * (max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A + J + C = 2 * max A (max J C))
    have hp := parallelogram_law_with_norm ℂ y x
    rw [hpx, hpy] at hp
    linear_combination hp / 4 + hprod / 2 + he / 2
  have hh := (concaveOn_rpow (p := (2:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (y+x))) (Set.mem_Ici.mpr (norm_nonneg (y-x)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (hex.n : ℝ) = 3 by norm_num [n]]
  calc
    _ ≤ log (2 * ((1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ ((2:ℝ)/3))) :=
      log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = _ := by
      rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity), logHt,
        ← hs, log_pow, Nat.cast_ofNat]
      ring

/-! ## Envelope -/

lemma envelope {x y : Qbar} (ω : Qbar) (hx : x^2 = X) (hy : y^2 = Y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hd : Y ≠ X) :
    ∃ R : Finset Qbar, R.card = 2 ∧ (y+x)/(y-x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let t := (y+x)/(y-x)
  have hne : t ≠ t⁻¹ := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX (by simpa using hx.symm)
    have hy0 : y ≠ 0 := by rintro rfl; exact hY (by simpa using hy.symm)
    have hr : (y+x)*(y-x) ≠ 0 := by
      rw [← sq_sub_sq, hy, hx, sub_ne_zero]
      exact_mod_cast hd
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hr
    unfold t
    rw [Ne, inv_div, div_eq_div_iff hb ha]
    intro he
    exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
  refine ⟨{t, t⁻¹}, Finset.card_pair hne, Finset.mem_insert_self .., ?_, ?_⟩
  · intro z hz σ
    have fixed {u : Qbar} {U : ℤ} (h : u^2 = U) : σ u = u ∨ σ u = -u := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, map_intCast]
    have ht : σ t = t ∨ σ t = t⁻¹ := by
      unfold t
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases fixed hx with ex | ex <;> rcases fixed hy with ey | ey <;> rw [ex, ey]
      · exact Or.inl rfl
      · right; rw [show -y+x = -(y-x) by ring, show -y-x = -(y+x) by ring, neg_div_neg_eq]
      · right; rw [sub_neg_eq_add, ← sub_eq_add_neg]
      · left; rw [← neg_add, neg_sub_neg, ← neg_sub y x, neg_div_neg_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]
  · intro z hz
    have : z⁻¹ ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact hne.symm
      · rwa [inv_inv]
    simpa [Ne, inv_eq_self₀, and_comm, and_left_comm, and_assoc] using this

lemma signed (h : PrimitiveSum A J C) :
    ∃ X Y : ℤ, X.natAbs = A ∧ Y.natAbs = J ∧ Y-X = C := by
  rcases h.eqn with h | h | h
  · exact ⟨-A, -J, by omega⟩
  · exact ⟨A, J, by omega⟩
  · exact ⟨-A, J, by omega⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma overhead :
    log 2 + hex.delta + max 0 (log 3 + budget 4) + log 3 / 2 ≤ 2.333 := by
  simp only [delta, e, budget]
  exact (@OAI.NumberTheory.Beal.Numerics.P.le (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real
    (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 2333) Bool.true (nat_lit 3))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4473780407101173065652249053263463406083461438518637364352272276051411321156560165751661010165141531972834477307856124481721000638396630601205597339648)) (nat_lit 1918002309314145626960853337984921378251938698853358275087866035993828396330863997001916069722209467080597666480992229106963236257354722492184684134400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4473780407101173065682033590993276846957838934637361896322780877447049975772649301871544637495084775970334202373427936355814070287396083032962155675648)) (nat_lit 1918002309314145626960853337984921378251938698853358275087866035993828396330863997001916069722209467080597666480992229106963236257354722492184684134400))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2333)) (nat_lit 1000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2333)) (nat_lit 1000))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real
    (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))))
    (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1448515258675834088020532773521661181200674663554250338545921189200562231025488622274135684504045890039199432295552395116099403776)) (nat_lit 812305574449457478392113530510669053741143674426508762256976439633189836271179381749992501788322142020720081336348702684269772800)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1448515258675834088032458966324809553061050932209821190638063327144237292868924084238947683459706011041163528771725048686183448576)) (nat_lit 812305574449457478392113530510669053741143674426508762256976439633189836271179381749992501788322142020720081336348702684269772800))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 2361183241434822606848))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1731727188720517644039812603460491241586688)) (nat_lit 1393796574908163946345982392040522594123776)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1731727188720517644042173786701926064193536)) (nat_lit 1393796574908163946345982392040522594123776))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 315156102962957530024703824788574901970074194174936185916622864737297591118388292222976)) (nat_lit 582800667667718721275838572047055671992722051715641856375543722921671285561562549452800)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 315156102962957530032273145752252449763987052414699998239543449719212058489791893733376)) (nat_lit 582800667667718721275838572047055671992722051715641856375543722921671285561562549452800))) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (Real.log (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068436)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068437)) (nat_lit 1180591620717411303424)))
    (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790215)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790216)) (nat_lit 1267650600228229401496703205376))) (Real.sqrt (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@OAI.NumberTheory.Beal.Numerics.P.pow (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 1)) (nat_lit 2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790215)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2195635245840476761639769790216)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068436)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 648506231209374068437)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.max (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log
    (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 315156102962957530024703824788574901970074194174936185916622864737297591118388292222976))
    (nat_lit 582800667667718721275838572047055671992722051715641856375543722921671285561562549452800)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 315156102962957530032273145752252449763987052414699998239543449719212058489791893733376)) (nat_lit 582800667667718721275838572047055671992722051715641856375543722921671285561562549452800))) OAI.NumberTheory.Beal.Numerics.P.zero (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast)
    (nat_lit 483) Bool.true (nat_lit 2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 275383855581842806525765028043546063582570723963547406311805157375)) (nat_lit 493651367196361812646490754767205151494820759690073959004582707200)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 275383855581842806520189841743913407797186794395385315935310053375)) (nat_lit 493651367196361812646490754767205151494820759690073959004582707200))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21089522479765847485567853174820548181374135453395098156803293184)) (nat_lit 4936513671963618126464907547672051514948207596900739590045827072)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21089522479765847485623605037816874739227974749076719060568244224)) (nat_lit 4936513671963618126464907547672051514948207596900739590045827072))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3273295013171879848904)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3273295013171879848908)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6270246388161456949585004747011267890249728)) (nat_lit 4181389724724491839037947176121567782371328)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6270246388161456949618061312391355406745600)) (nat_lit 4181389724724491839037947176121567782371328))) (@OAI.NumberTheory.Beal.Numerics.P.mul
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924452)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924454)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (nat_lit 72) (nat_lit 383123885216472214589586756787577295904684780545900543)
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924452)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924454)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3135123194080728474792502373505633945124864)) (nat_lit 4181389724724491839037947176121567782371328)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3135123194080728474809030656195677703372800)) (nat_lit 4181389724724491839037947176121567782371328))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6546590026343759697808)) (nat_lit 3541774862152233910272)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6546590026343759697816)) (nat_lit 3541774862152233910272))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 3))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924452)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 1636647506585939924454)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (nat_lit 72) (nat_lit 383123885216472214589586756787577295904684780545900543) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924452)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1636647506585939924454)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 483) Bool.true (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 2333) Bool.true (nat_lit 3)) (@Eq.refl Bool Bool.true))

end DegreeSix

open DegreeSix

theorem degreeSix_of_global_q852_oai (hg : Global Shape.Local) : DegreeSix where
  bound {A J C a b i j} h hi hj fa fj fc := by
    obtain ⟨X, Y, hX, hY, hd⟩ := signed h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
    obtain ⟨ω, hω⟩ := hex.exists_root Qbar
    obtain ⟨R, card, mem, stable, avoid⟩ :=
      envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
        (by have := h.c_pos; omega)
    let g (p : Nat.Primes) := i * A.factorization p.val + j * J.factorization p.val - hex.vd p.val
    have hs : HasPrimeSum g (i * log A + j * log J - log 3 / 2) :=
      (((HasPrimeSum.factorization A).const_mul i).add
        ((HasPrimeSum.factorization J).const_mul j)).sub (HasPrimeSum.three.div_const 2)
    have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
    let L := max (logHt A J C / 3) 10
    have hb : primeSum g ≤
        log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
      apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ g cap hω stable avoid
        (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
      · intro _ σ
        rw [map_add, map_sub]
        exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
          (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
      · intro p σ
        simp only [map_add, map_sub]
        refine ⟨fun _ ↦ g p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
        exact local_estimate_q852 h hi hj fa fj fc hX hY hd
          (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      · have : 10 ≤ L := le_max_right ..
        rw [hc.eq]
        linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
    rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
    change _ ≤ L + _
    linear_combination hb + overhead

end OAI.NumberTheory.Beal.Cyclic
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Cyclic.degreeSix_of_global_q852_oai := @OAI.NumberTheory.Beal.Cyclic.degreeSix_of_global_q852_oai
