-- Prove2me | solution 1 for OAI.NumberTheory.Beal.exclude33k_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:56:46.509659+00:00
-- url     : https://prove2.me/submissions/b7f3db79-41de-4de9-b68d-5f95d62e8760

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_dd.hex_4e.Def_OAIQ852BL011
import Definitions.hex_d7.hex_21.Def_OAIQ852BL012

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Cover
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

-- q852 port: named copy of Lean's auxiliary `weightLog._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

end Shape

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Global
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

lemma congr (h : HasPrimeSum f x) (eq : ∀ p, f p = g p) : HasPrimeSum g x :=
  funext eq ▸ h

lemma zero : HasPrimeSum (fun _ => 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [primeSum]⟩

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

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Local
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Beal_Cyclic_Score
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Beal_Jets_Valuation
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

theorem VExact.add_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x + y) (min a b) := by
  rcases h.lt_or_gt with h|h
  · rw [min_eq_left h.le]
    exact hx.add_of_lt hy.bound h
  · rw [add_comm, min_eq_right h.le]
    exact hy.add_of_lt hx.bound h

theorem VExact.sub_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x - y) (min a b) := by
  rw [sub_eq_add_neg]
  exact hx.add_of_ne hy.neg h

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d :=
  hx.bound.neg.exact hx.val.neg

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberLocal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Shape

namespace Fiber

-- q852 port: named copy of Lean's auxiliary `q._proof_3` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `q._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

lemma k_pos (F : Fiber) : 0 < F.k := by unfold k; split <;> decide

lemma d_pos (F : Fiber) : 0 < F.d := by cases F <;> simp [d, s, k, n]

lemma one_lt_q (F : Fiber) : 1 < F.q := by cases F <;> norm_num [q]

-- q852 port: named copy of Lean's auxiliary `minM._proof_1` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.minM.q852aux_1 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

-- q852 port: named copy of Lean's auxiliary `cap._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

lemma mate_pow {K : Type*} [Ring K] (F : Fiber) (a : K) :
    (F.mate a) ^ F.k = a ^ F.k := by
  unfold mate k
  split <;> simp

section
variable {p : ℕ} [Fact p.Prime]

variable {F : Fiber} {M j : ℝ} {X Y : PadicAlgCl p} {x g : ℝ}

lemma Input.padMin (h : F.Input M j X Y g) {a b : PadicAlgCl p}
    (ha : a ^ F.k = X) (hb : b ^ F.k = Y) :
    F.s.padMin a b = 0 := by
  subst X Y
  obtain ⟨hx,hy,cop,-,-,-,-⟩ := h
  have vx := hx.one.val.of_pow F.k_pos.ne'
  have vy := hy.one.val.of_pow F.k_pos.ne'
  rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
  rw [cop, zero_div, mul_zero]

end

private lemma safe (F : Fiber) (p : ℕ) : Safe F p := by
  rw [safe_iff]
  cases F <;>
    simp [u, offset, loss, s, same, minM, cap, vf, vd, wild, n]
  all_goals split_ifs <;> first | omega | norm_num

variable {F : Fiber} {p : Nat.Primes} {M j : ℝ}
  {X Y r : PadicAlgCl p.val} {x y tax t : ℝ}

private lemma inactive (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p F.q r (-tax - F.loss p.val) := by
  have S := F.safe p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (F.u p.val) := by
    unfold k u
    split
    · rw [Nat.cast_one]; exact .one
    · rw [Nat.cast_ofNat]; exact .two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have vd := F.d_pos
  have hp : JExact (r ^ F.k) (x-y) (x-y - (tax + (x+y)/F.d)) := by
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (by gcongr; linarith))
      (hy.rebate.mono (by gcongr; linarith))
  have h := hp.of_pow hk
  rw [sub_sub _ (tax + _) _] at h
  have vu := S.u_nonneg
  refine .inactive h (by positivity) (le_min ?_ ?_)
  · linarith only [nn, S.base]
  · have abs_eq : |x - y| = x + y := by
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith only [cop, min_eq_left h]
      · rw [abs_of_nonneg (by linarith)]
        linarith only [cop, min_eq_right h]
    rw [abs_div, abs_eq, abs_of_nonneg (Nat.cast_nonneg _), div_div, d]
    linarith only [S.cost]

lemma Valid.min_three (h : F.Valid M j) : 3 ≤ M :=
  le_trans (by unfold minM; split <;> norm_num) h.lower

/-- Scale the pair of unit score-tests by z=t−offset/(1−1/M),
so even in the wild branches both tests fit their depth budgets. -/
private lemma active_scale (h : F.Valid M j) (ht : M ≤ t) (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p.val),
        JExact (r - ε b) (t - F.u p.val) (t - F.u p.val - 1) →
        F.s.Local p F.q r (g b)) ∧
      2 * (j*t - F.loss p.val) ≤ g true + g F.same := by
  have S := F.safe p.val
  let D := (M-1)/M
  let O := F.offset p.val
  let z := t - O/D
  have hm := h.min_three
  have pm : 0 < M := by linarith only [hm]
  have pd : 0 < D := div_pos (by linarith only [hm]) pm
  have leD : D ≤ 1 := (div_le_one pm).mpr (by linarith)
  have md : M * D = M - 1 := mul_div_cancel₀ _ pm.ne'
  have off : O ≤ M-1 := S.off1.trans (by gcongr; exact h.lower)
  have pz : 0 ≤ z := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ pd]
    exact off.trans (by rw [← md]; gcongr)
  have od : O / D * D = O := div_mul_cancel₀ _ pd.ne'
  refine ⟨fun b => 2*F.s.vf p.val b + z*F.unitGain M b, ?_, ?_⟩
  · intro b r hr
    have dep : t - O ≤ F.s.depth p.val b (t - F.u p.val) := by
      unfold O offset depth
      linarith only [S.vf b]
    refine Local.scaled b z D (F.unitGain M b) hr.bound ?_ pz pd.le leD ?_ ?_ le_rfl le_rfl
    · unfold O offset at off
      linarith only [off,ht]
    · exact le_trans (sub_le_sub_left (le_div_self S.off0 pd leD) t) dep
    · unfold z
      linarith only [dep, od, md,
        mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr leD)]
  · have e : O/D*j ≤ F.cap * O := calc
      _ ≤ O/D * (F.cap * D) :=
        mul_le_mul_of_nonneg_left h.capped (div_nonneg S.off0 pd.le)
      _ = _ := by rw [mul_left_comm, od]
    have e' := e.trans S.compensate
    have tame := mul_le_mul_of_nonneg_left h.tame pz
    unfold z at *
    linarith only [tame,e']

/-- Mean local gain on the two roots. -/
lemma Input.gain (h : F.Valid M j) {g : ℝ} (inp : F.Input M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  obtain @⟨t,x,y,tax,hx,hy,cop,ht,hm,nn,le⟩ := inp
  rcases hm with h0 | hm
  · refine ⟨_, _, inactive hx hy cop nn hr,
      inactive hx hy cop nn ((F.mate_pow r).trans hr), ?_⟩
    rw [h0] at le
    linarith only [le]
  have ht3 := h.min_three.trans hm
  -- X and Y are units here.
  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.one.val.sub_of_ne hy.one.val eq
      rw [cop] at e
      linarith only [ht3, ht.val.unique e]
  have close : JExact (r ^ F.k - 1) t (t - 1) := by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, vy, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scale h hm p
  have enough : 2 * (g - F.loss p.val) ≤ G true + G F.same :=
    (show _ ≤ 2 * (j*t - F.loss p.val) from by linarith only [le, nn]).trans total
  unfold k at close
  unfold u at good
  unfold same at enough
  unfold mate
  by_cases eq : F = three
  · simp only [ite_eq_left eq, pow_one] at close
    simp only [ite_eq_left eq, sub_zero] at good
    rw [decide_eq_true eq] at enough
    rw [ite_eq_left eq]
    exact ⟨_, _, good true r close, good true r close, enough⟩
  · rw [ite_eq_right eq] at close good ⊢
    rw [decide_eq_false eq] at enough
    let v := VExact.two (p := p.val)
    rcases close.peel_sq_one v (by linarith only [ht3,v.two_le])
        (by linarith only [ht3,v.two_le]) with ⟨e,_⟩|⟨e,_⟩
    · exact ⟨_, _, good true r e,
        good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩
    · rw [add_comm (G true)] at enough
      exact ⟨_, _, good false r (by simpa [ε] using e),
        good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩

end Fiber

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Shape
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

lemma cases (h : s.Root w) (hz : s.Root z) : z = w ∨ z = -w - s.e := by
  rw [← sub_eq_zero (a := z), ← sub_eq_zero (a := z) (b := -w - _), ← mul_eq_zero]
  unfold Root at *
  linear_combination hz - h

open scoped ComplexConjugate

lemma conj_ne {w : ℂ} (h : s.Root w) : conj w ≠ w := by
  intro he
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  apply s.no_real_root x
  unfold Root at *
  exact_mod_cast h

end Root
end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberGlobal
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Real

variable {F : Fiber} {M j : ℝ}

-- q852 port: named copy of Lean's auxiliary `totalLoss._proof_2` (the carver cannot track `_proof_N` references)
theorem _root_.OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2 :
    Nat.AtLeastTwo
      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) := by
  intros; first | exact inferInstance | exact le_rfl

private lemma sum_loss (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

variable {ι : Type}

variable {X Y : ι → Qbar}

private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

private lemma Family.avoids (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

private lemma envelope [Fintype ι] (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.avoids i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i,h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h|⟨r,h,rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h|⟨r,h,rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

private lemma arch_pow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private lemma roots (F : Fiber) (X Y : Qbar) : Nonempty (Roots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]

private lemma localPair (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.Input M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

/-- Bound a sum of input gains across all primes. -/
theorem bound [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (h : F.Valid M j) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.Input M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (roots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub F.sum_loss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Numerics_Raw
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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
-- module Solutions.OAIQ852BL.Beal_Cyclic_FiberNumbers
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Shape

lemma d_four : four.d = 4 := by simp [d, k, s, n] <;> norm_num

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalRoot
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable [Fact p.Prime]

theorem val_n : VExact p (s.n : PadicAlgCl p) (s.wild p) :=
  VExact.prime s.n_prime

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

theorem Root.jet_vel (hw : s.Root w) : JBound (s.vel w) 0 (-s.vd p) :=
  hw.jet.bound.add ((JBound.natCast s.e).mono le_rfl (neg_nonpos.mpr (s.vd_nonneg p)))

theorem Root.loss (hw : s.Root w) : JExact w 0 (0-1) :=
  hw.jet.mono (by linarith [s.vd_le p])

theorem Root.jet_det (hw : s.Root w) : JExact (s.det w) (s.vd p) (s.vd p - 1) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := (JExact.two_of VExact.two).mul_loss hw.loss
    rw [add_zero] at h
    exact h
  | hex =>
    apply ((hw.jet.bound.add hw.jet_vel).exact hw.val_det).mono
    simp only [vd]
    linarith [hex.wild_le p]

end Cyclic.Shape
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Eisenstein integers

Realized as `QuadraticAlgebra ℤ (-1) (-1)`, for elementary descents.
We supply a Euclidean domain structure (in particular PID, UFD)
and describe the units. Compare the Gaussian instance and the more general
number field PID results in Mathlib.
-/

section

namespace OAI.NumberTheory.Beal

namespace Eisenstein

open QuadraticAlgebra

variable {z : Eisenstein}

theorem sqrtm3_sq : sqrtm3 ^ 2 = -3 := by decide
theorem sqrtm3_norm : sqrtm3.norm = 3 := by decide
theorem sqrtm3_star : star sqrtm3 = - sqrtm3 := by decide
theorem omega_sq : (ω : Eisenstein) ^ 2 = -1 - ω := by decide

theorem isUnit_iff : IsUnit z ↔ z.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonneg z
  omega

theorem unit_cases (hz : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω ∨ z = ω ^ 2 ∨ z = -ω ^ 2 := by
  rcases z with ⟨x,y⟩
  rw [isUnit_iff, norm_def] at hz
  change x*x + -1*x*y - -1*y*y = 1 at hz
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  interval_cases x <;> interval_cases y <;> revert hz <;> decide

theorem unit_cube (hz : IsUnit z) : z ^ 3 = 1 ∨ z ^ 3 = -1 := by
  rcases unit_cases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end Eisenstein
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_TwoCube
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Eisenstein
open QuadraticAlgebra

theorem coprime_coord {α : Eisenstein} (h : IsCoprime α (star α)) :
    IsCoprime α.re α.im := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a.re + b.re, -a.im - b.re + b.im, ?_⟩
  have h' := congrArg re h
  simp only [re_add, re_mul, re_star, im_star, re_one] at h'
  linear_combination h'

variable {x y z : ℤ} {n : ℕ}

private theorem p3 : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three

/-- The cube pair gives an Eisenstein integer α, after removing possible
common factor `sqrtm3`. We place ω on both sides of the pair to simplify trace. -/
theorem pair (hc : IsCoprime x y) :
    ∃ e : ℕ, ∃ α : Eisenstein, e ≤ 1 ∧ (e = 1 ↔ 3 ∣ x+y) ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * α ∧
      IsCoprime α.norm (x+y) ∧ IsCoprime α.norm 3 := by
  have hx : IsCoprime x (x+y) := by simpa [add_comm] using hc.add_mul_left_right 1
  have hy : IsCoprime y (x+y) := by simpa using hc.symm.add_mul_left_right 1
  by_cases hd : 3 ∣ x+y
  · obtain ⟨k,hk⟩ := hd
    obtain rfl : x = 3*k-y := by omega
    let α : Eisenstein := ⟨2*k-y,k⟩
    have hα : IsCoprime α.norm (3*k-y+y) := by
      rw [show α.norm = -((3*k-y)*y) + (3*k-y+y)*k by simp only [α,norm_def]; ring]
      exact (hx.mul_left hy).neg_left.add_mul_left_left k
    refine ⟨1,α,le_rfl,by simp [hk], ?_, hα, hα.of_isCoprime_of_dvd_right ⟨k,hk⟩⟩
    ext <;> simp [sqrtm3, sq, α] <;> ring
  refine ⟨0,ω * (x : Eisenstein) + ω^2 * (y : Eisenstein),by decide, by simp [hd], by simp, ?_⟩
  have hc3 := p3.coprime_iff_not_dvd.mpr hd
  have he : (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm =
      -(3*(x*y)) + (x+y)*(x+y) := by simp [norm_def,sq] <;> ring
  rw [he]
  refine ⟨(hc3.mul_left (hx.mul_left hy)).neg_left.add_mul_left_left _, ?_⟩
  rw [add_comm, ← mul_neg]
  exact (hc3.symm.mul_left hc3.symm).add_mul_left_left _

private theorem unit_absorb (hn : ¬3 ∣ n) {u : Eisenstein} (hu : IsUnit u) :
    ∃ v : Eisenstein, u = v ^ n ∨ u = -(v ^ n) := by
  have hsq : (n*n)%3 = 1 := by
    rw [Nat.mul_mod]
    rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h|h <;> rw [h]
  refine ⟨u^n, ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, n*n = 1 + 3*k := ⟨n*n/3, by omega⟩
  rw [← pow_mul, hk, pow_add, pow_one, pow_mul]
  rcases unit_cube hu with h|h
  · simp [h]
  rcases Nat.even_or_odd k with he|ho
  · simp [h, he.neg_one_pow]
  · simp [h, ho.neg_one_pow]

theorem absorb (hn : ¬3 ∣ n) {u α : Eisenstein}
    (h : Associated (u ^ n) α) :
    ∃ β : Eisenstein, α = β ^ n ∨ (¬Odd n ∧ α = -(β ^ n)) := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨v,hv|hv⟩ := unit_absorb hn w.isUnit
  · exact ⟨u*v, Or.inl (by rw [mul_pow,hv])⟩
  rw [hv, mul_neg, ← mul_pow]
  by_cases ho : Odd n
  · exact ⟨-(u*v), Or.inl (by rw [ho.neg_pow])⟩
  · exact ⟨u*v, Or.inr ⟨ho,rfl⟩⟩

/-- Coprimality against the conjugate follows by testing the trace. -/
theorem pair_coprime {d α : Eisenstein}
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = d * α)
    (hc : IsCoprime α.norm (x+y)) : IsCoprime α (star α) := by
  have hc' : IsCoprime (α.norm : Eisenstein) ((x+y : ℤ) : Eisenstein) :=
    hc.map (Int.castRingHom Eisenstein)
  have ht : star d * star α + d * α = -((x+y : ℤ) : Eisenstein) := by
    rw [← star_mul', ← he]
    ext <;> simp [sq] <;> ring
  rw [cast_norm] at hc'
  have hn := hc'.of_mul_left_left.neg_right
  rw [← ht] at hn
  exact hn.of_add_mul_right_right.of_mul_right_right

private theorem splitElem {α : Eisenstein} {t : ℤ}
    (hc : IsCoprime α (star α)) (ht : IsCoprime α.norm t)
    (hn : ¬3 ∣ n) (he : α.norm * t = z ^ n) :
    ∃ β : Eisenstein,
      (α = β^n ∨ (¬Odd n ∧ α = -(β^n))) ∧
      IsCoprime β (star β) := by
  have he' := congrArg (Int.cast (R := Eisenstein)) he
  rw [Int.cast_mul, Int.cast_pow, cast_norm, mul_assoc] at he'
  have ht' : IsCoprime (α.norm : Eisenstein) (t : Eisenstein) :=
    ht.map (Int.castRingHom Eisenstein)
  rw [cast_norm] at ht'
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (hc.mul_right ht'.of_mul_left_left) he'
  obtain ⟨β,hβ⟩ := absorb hn hu
  obtain ⟨k,rfl⟩ : β ∣ α := by
    have hd : β ∣ β^n := dvd_pow_self _ (by omega)
    rcases hβ with rfl | ⟨_,rfl⟩
    · exact hd
    · exact dvd_neg.mpr hd
  rw [star_mul'] at hc
  exact ⟨β,hβ,hc.of_mul_left_left.of_mul_right_left⟩

private theorem splitRest {w : ℤ} {e : ℕ}
    (hn : n ≠ 0) (hz : 0 < z) (hw : 0 ≤ w)
    (he : e ≤ 1) (h : w ^ n * (3^e * (x+y)) = z ^ n) :
    0 < w ∧ ∃ s : ℤ, 0 < s ∧ z = 3^e * s * w ∧
      x+y = 3^(e*(n-1))*s^n := by
  obtain ⟨k,rfl⟩ : w ∣ z := (Int.pow_dvd_pow_iff hn).mp ⟨_,h.symm⟩
  have hk : 0 < k := pos_of_mul_pos_right hz hw
  have hw' : 0 < w := pos_of_mul_pos_left hz hk.le
  rw [mul_pow] at h
  have h' := mul_left_cancel₀ (pow_ne_zero n hw'.ne') h
  obtain ⟨s,rfl⟩ : (3:ℤ)^e ∣ k := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · simp
    · rw [pow_one] at h' ⊢
      exact p3.dvd_of_dvd_pow ⟨_, h'.symm⟩
  have hp : 0 < (3:ℤ)^e := pow_pos (by decide) _
  refine ⟨hw',s,pos_of_mul_pos_right hk hp.le, mul_comm .., ?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [h',mul_pow,pow_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

private theorem three_z (hn : n ≠ 0) (he : x^3+y^3 = z^n) :
    3 ∣ x+y ↔ 3 ∣ z := by
  have h : (x+y)^3 = z^n + 3*(x*y*(x+y)) := by rw [← he]; ring
  rw [← p3.dvd_pow_iff_dvd hn (a := z),
    ← p3.dvd_pow_iff_dvd (by decide : 3 ≠ 0), h, dvd_add_left (dvd_mul_right ..)]

/-- Eisenstein power factorization for a primitive two-cube solution, up to sign. -/
theorem split_pm (hn : ¬3 ∣ n) (hc : IsCoprime x y) (hz : 0 < z)
    (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n ∨
        (¬Odd n ∧ ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(sqrtm3^e * β^n))) := by
  obtain ⟨e,α,he1,hes,hα,hs,h3⟩ := pair hc
  have hq : x^2 - x*y + y^2 = 3^e * α.norm := by
    calc
      _ = (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm := by
        simp [norm_def,sq] <;> ring
      _ = _ := by rw [hα,map_mul,map_pow,sqrtm3_norm]
  have hp : α.norm * (3^e * (x+y)) = z^n := by
    rw [← he, ← mul_assoc, mul_comm α.norm, ← hq]; ring
  obtain ⟨β,hβ,hcβ⟩ :=
    splitElem (pair_coprime hα hs) (h3.pow_right.mul_right hs) hn hp
  have hn0 : n ≠ 0 := by omega
  have ht : α.norm = β.norm ^ n := by
    rcases hβ with rfl | ⟨_,rfl⟩ <;> simp
  rw [ht] at hq hp hs h3
  obtain ⟨hw,s,hsp,hze,hse⟩ := splitRest hn0 hz (norm_nonneg _) he1 hp
  refine ⟨e,s,β,⟨he1,hes,hes.trans (three_z hn0 he),hse,hq,hze,hsp,hw,hcβ,
    h3.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0),
    hs.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0)⟩, ?_⟩
  rcases hβ with rfl | ⟨hno,rfl⟩
  · exact Or.inl hα
  · exact Or.inr ⟨hno, hα.trans (mul_neg ..)⟩

/-- Eisenstein power factorization for a primitive two-cube solution,
for odd exponent coprime to 3. -/
theorem split (hn : ¬3 ∣ n) (ho : Odd n) (hc : IsCoprime x y)
    (hz : 0 < z) (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n := by
  obtain ⟨e,s,β,hd,h|⟨hno,_⟩⟩ := split_pm hn hc hz he
  · exact ⟨e,s,β,hd,h⟩
  · exact (hno ho).elim

end OAI.NumberTheory.Beal.Eisenstein
end

section
-- module Solutions.OAIQ852BL.Beal_Pair_SieveProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair

/-! ## Bit operations -/

theorem unionBit {n k a : ℕ} {f : ℕ → ℕ} (ha : a < n)
    (h : (f a).testBit k) : (unionBits n f).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((f n) ||| unionBits n f).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (show a ≤ n by omega) with hlt | heq
    · exact .inr (ih hlt)
    · exact .inl (heq ▸ h)

theorem low_eq (n : ℕ) : low n = 2^n - 1 := by
  unfold low
  change (1 <<< n) - 1 = _
  rw [Nat.one_shiftLeft]

theorem testBit_low {n k : ℕ} (hk : k < n) : (low n).testBit k := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private theorem copies_succ {q n w : ℕ} (hq : 0 < q) :
    copies q (n+1) w = 2^q * copies q n w + w := by
  have hp : 2 ≤ 2^q := Nat.one_lt_two_pow (by omega)
  have hf (b : ℕ) : copies q b w =
      (∑ i ∈ Finset.range b, (2^q)^i) * w := by
    rw [Nat.geomSum_eq hp, copies, low_eq, low_eq, pow_mul]
    rfl
  rw [hf, hf, geom_sum_succ, add_mul, mul_assoc, one_mul]

theorem copies_bit {q n w k : ℕ} (hq : 0 < q) (hw : w < 2^q)
    (hk : k < q*n) : (copies q n w).testBit k = w.testBit (k % q) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    rw [copies_succ hq, Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      have he : (k-q)%q = k%q := by
        rw [← Nat.add_mod_right (k-q) q, Nat.sub_add_cancel (by omega)]
      rw [ih (by omega), he]

/-! ## Power-residue masks -/

variable {i j Z : ℕ} {y : ℤ}

/-! ## Sieve and exact tests -/

private theorem not_empty {m k : ℕ} (h : m.testBit k) : m.beq 0 = false := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hm

/-- A bit present through all masks survives sifting. -/
theorem sift_bit {α : Type} {f : α → ℕ} {l : List α} {m k : ℕ}
    (hf : ∀ q ∈ l, (f q).testBit k) (hm : m.testBit k) :
    (sift f l m).testBit k := by
  induction l generalizing m with
  | nil => exact hm
  | cons q l ih =>
    have he : sift f (q :: l) m = sift f l (m &&& f q) := by
      change Bool.rec (motive := fun _ => ℕ)
        (sift f l (m &&& f q)) 0 (m.beq 0) = _
      rw [not_empty hm]
    rw [he]
    apply ih
    · exact fun q' h => hf q' (.tail _ h)
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, hf q (.head ..)⟩

/-! ## Direct sieve -/

end OAI.NumberTheory.Beal.Pair
end
end

section
-- module Solutions.OAIQ852BL.Beal_TwoCubes_Data
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

namespace Solution

variable (S : Solution)

theorem odd : Odd S.n := S.prime.odd_of_ne_two (by have := S.five; omega)

theorem equation : sqrtm3 ^ S.e * S.Y =
    -(3 ^ (S.e * (S.n-1)) * (S.s : Eisenstein) ^ S.n) := S.eqn

theorem polar : (S.A : Eisenstein) + S.B * sqrtm3 = 2 * S.α := by
  ext <;> simp [A, B, sqrtm3] <;> ring

theorem polar' : (S.A : Eisenstein) - S.B * sqrtm3 = 2 * star S.α := by
  ext <;> simp [A, B, sqrtm3] <;> ring

theorem circle : S.A ^ 2 + 3 * S.B ^ 2 = 4 * S.α.norm := by
  rw [A, B, norm_def]
  ring

theorem off_diag : S.A ≠ S.B := by
  intro h
  have eq : S.α.re = S.α.im := by unfold A B at h; omega
  have u := (coprime_coord S.coprime).isUnit_of_dvd (dvd_of_eq eq)
  have c := S.circle
  rw [h, B, ← eq] at c
  rcases Int.isUnit_iff.mp u with e|e <;>
    rw [e] at c <;> linarith only [S.big, c]

private theorem negated : ∃ T : Solution, T.A = -S.A := by
  refine ⟨{ S with
    α := -S.α
    s := -S.s
    big := by simpa using S.big
    coprime := by simpa using S.coprime.neg_left.neg_right
    ne := neg_ne_zero.mpr S.ne
    eqn := ?_
  }, ?_⟩
  · rw [S.odd.neg_pow, Int.cast_neg, S.odd.neg_pow, star_neg, mul_neg,
      ← neg_add, mul_neg, mul_neg, S.eqn]
  · simp [A] <;> ring

private theorem conjugate : ∃ T : Solution, T.A = S.A ∧ T.B = -S.B := by
  refine ⟨{ S with
    α := star S.α
    s := (-1)^S.e * S.s
    big := by simpa using S.big
    coprime := by simpa using S.coprime.symm
    ne := mul_ne_zero (pow_ne_zero _ (by decide)) S.ne
    eqn := ?_
  }, ?_, ?_⟩
  · have h := S.eqn
    rw [← star_pow, star_star]
    rcases S.case_e with e|e
    · simp only [e, pow_zero, one_mul] at h ⊢
      rwa [add_comm]
    · simp only [e, pow_one, neg_one_mul] at h ⊢
      rw [Int.cast_neg, S.odd.neg_pow, mul_neg]
      rw [← sub_eq_add_neg, ← neg_sub, mul_neg, sub_eq_add_neg, h]
  · simp [A] <;> ring
  · simp [B]

include S in
theorem normalized : ∃ T : Solution, 0 ≤ T.A ∧ 0 ≤ T.B := by
  obtain ⟨U,hu⟩ : ∃ U : Solution, 0 ≤ U.A := by
    obtain ⟨T,ht⟩ := S.negated
    by_cases h : 0 ≤ S.A
    · exact ⟨S,h⟩
    · exact ⟨T,by omega⟩
  obtain ⟨T,a,b⟩ := U.conjugate
  by_cases h : 0 ≤ U.B
  · exact ⟨U,hu,h⟩
  · exact ⟨T,by omega⟩

end Solution

variable {x y z s : ℤ} {n e : ℕ} {α : Eisenstein}

private theorem not_isUnit (d : SplitData x y z n e s α)
    (hn : 5 ≤ n) (hx : x ≠ 0) (hy : y ≠ 0) : α.norm ≠ 1 := by
  intro h
  have norm := d.norm_eq
  rw [h, one_pow, mul_one] at norm
  have le : (x+y)^2 ≤ 4 * 3^e := by rw [← norm]; nlinarith [sq_nonneg (x-y)]
  have eq := d.sum_eq
  have sp : 1 ≤ s := d.s_pos
  rcases (show e = 0 ∨ e = 1 by have := d.e_le; omega) with rfl|rfl
  · simp only [zero_mul, pow_zero, one_mul] at norm le eq
    have small : x+y < 3 := by nlinarith only [le]
    have one : s = 1 := by
      by_contra ne
      have large : (2:ℤ)^5 ≤ s^n := by
        calc
          _ ≤ s^5 := by gcongr; omega
          _ ≤ _ := by gcongr
      linarith only [eq, small, large]
    rw [one, one_pow] at eq
    apply mul_ne_zero hx hy
    linarith only [congrArg (· ^ 2) eq, norm]
  · simp only [pow_one, one_mul] at le eq
    have small : x+y < 4 := by nlinarith only [le]
    have large : (3:ℤ)^4 * 1^n ≤ 3^(n-1) * s^n := by gcongr <;> omega
    rw [one_pow] at large
    linarith only [eq, small, large]

private theorem seven (coord : IsCoprime α.re α.im)
    (three : IsCoprime α.norm 3) (ne : α.norm ≠ 1) : 7 ≤ α.norm := by
  rw [Int.isCoprime_iff_gcd_eq_one] at coord three
  by_contra! h
  rcases α with ⟨a,b⟩
  obtain ⟨al,au,bl,bu⟩ : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2 := by
    simp only [norm_def] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [h, sq_nonneg (2*a-b), sq_nonneg (2*b-a)]
  interval_cases a <;> interval_cases b <;> revert h coord three ne <;> decide

theorem exists_solution (hp : n.Prime) (hn : 5 ≤ n)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (hc : IsCoprime x y) (eq : x^3 + y^3 = z^n) : Nonempty Solution := by
  have nd : ¬3 ∣ n := fun h => by have := (Nat.dvd_prime hp).mp h; omega
  obtain ⟨e,s,α,d,spl⟩ :=
    Eisenstein.split nd (hp.odd_of_ne_two (by omega)) hc hz eq
  refine ⟨⟨n,e,α,s,hp,hn,by have := d.e_le; omega, ?_, d.coprime, d.s_pos.ne', ?_⟩⟩
  · exact seven (coprime_coord d.coprime) d.coprime_three (not_isUnit d hn hx hy)
  · have sum := congrArg (Int.cast (R := Eisenstein)) d.sum_eq
    push_cast at sum
    rw [← sum, mul_add, ← mul_assoc, ← mul_pow, mul_neg_one, ← sqrtm3_star,
      ← star_pow, ← star_mul', ← spl]
    ext <;> simp [sq] <;> ring

theorem lift_omega {R : Type*} [CommRing R] {w : R} (h : w^2 + w + 1 = 0) :
    ∃ f : Eisenstein →+* R, f ω = w := by
  have eq : w * w = (-1:ℤ) • (1:R) + (-1:ℤ) • w := by
    simp; linear_combination h
  exact ⟨(QuadraticAlgebra.lift ⟨w,eq⟩).toRingHom, by simp⟩

theorem expand {R : Type*} [CommRing R] (f : Eisenstein →+* R) (z : Eisenstein) :
    f z = z.re + z.im * f ω := by
  conv_lhs =>
    rw [show z = (z.re : Eisenstein) + (z.im : Eisenstein) * ω from by ext <;> simp]
  simp

namespace Solution

variable (S : Solution)

theorem prod : S.X * S.Z =
    (((-1) ^ S.e * S.α.norm ^ S.n : ℤ) : Eisenstein) := by
  rw [Z, mul_left_comm, ← cast_norm, X, map_pow]
  push_cast
  rfl

theorem q_pos : 0 < S.α.norm := by have := S.big; omega

theorem cop_XZ : IsCoprime S.X S.Z := by
  have : IsCoprime S.X (star S.X) := by
    rw [X, star_pow]
    exact S.coprime.pow
  rcases S.case_e with e|e
  · simpa [Z, e]
  · simpa [Z, e] using this.neg_right

end Solution
end OAI.NumberTheory.Beal.TwoCubes
end
end

section
-- module Solutions.OAIQ852BL.Beal_TwoCubes_Factor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

namespace Solution

/-- Factor a power difference. The two factors generate an ideal containing n. -/
private lemma factor {R : Type*} [CommRing R] {x y : R} (c : IsCoprime x y) (n : ℕ) :
    ∃ g a b : R, (x - y) * g = x^n - y^n ∧ a * (x - y) + b * g = n := by
  let g := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have z : (n : R) ∈ Ideal.span {x-y, g} := by
    let f := Ideal.Quotient.mk (Ideal.span {x-y, g})
    have e : f x = f y := Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
    have u := (c.map f).symm.isUnit_of_dvd (dvd_of_eq e.symm)
    have z : f g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    unfold g at z
    rw [RingHom.map_geom_sum₂, e, geom_sum₂_self, (u.pow _).mul_left_eq_zero] at z
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_natCast])
  obtain ⟨a,b,z⟩ := Ideal.mem_span_pair.mp z
  exact ⟨g,a,b,(Commute.all x y).mul_geom_sum₂ n,z⟩

private lemma shift {x f g a b n : ℤ} (c : IsCoprime x n)
    (id : a*f + b*g = n) (dvd : x ∣ f) : IsCoprime x g := by
  obtain ⟨r,h⟩ := dvd_mul_of_dvd_right dvd a
  rw [← id, h, add_comm] at c
  exact c.of_add_mul_left_right.of_mul_right_right

private lemma extract {D f g s a b : ℤ} {n : ℕ} (pn : Prime (n:ℤ)) (odd : Odd n)
    (dn : D ≠ 0) (c : IsCoprime D n) (ne : s ≠ 0) (dvd : D ∣ f)
    (eq : f*g = D^(n-1) * s^n) (id : a*f + b*g = n) :
    ∃ i : ℕ, ∃ d : ℤ, d ≠ 0 ∧ f = D^(n-1) * ((n:ℤ)^i * d^n) := by
  obtain ⟨k,rfl⟩ : D^(n-1) ∣ f :=
    (shift c id dvd).pow_left.dvd_of_dvd_mul_right ⟨_,eq⟩
  rw [mul_assoc] at eq
  have prod := mul_left_cancel₀ (pow_ne_zero _ dn) eq
  have nk : k ≠ 0 := left_ne_zero_of_mul (prod.symm ▸ pow_ne_zero _ ne)
  obtain ⟨i,l,nd,rfl⟩ := WfDvdMonoid.max_power_factor nk pn.irreducible
  have cp := (pn.coprime_iff_not_dvd.mpr nd).symm
  rw [mul_comm _ l, mul_assoc] at prod
  obtain ⟨d,rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
    (cp.pow_right.mul_right (shift cp id (dvd_mul_of_dvd_right (dvd_mul_left ..) _))) odd prod
  refine ⟨i,d,?_,rfl⟩
  rintro rfl
  exact nk (by rw [zero_pow odd.pos.ne', mul_zero])

/-- Project the factorization and ideal identity to integers. -/
private lemma project {r x y : Eisenstein} (c : IsCoprime x y) {n : ℕ}
    (hr : r.re = 1) {f z : ℤ} (ne : z ≠ 0)
    (hf : r * (x-y) = -(f : Eisenstein))
    (eq : r * (x^n - y^n) = -(z : Eisenstein)) :
    ∃ g a b : ℤ, f*g = z ∧ a*f + b*g = n := by
  obtain ⟨g,a,b,fact,id⟩ := factor c n
  rw [← fact, ← mul_assoc, hf, neg_mul, neg_inj] at eq
  have fg : f*g.re = z := by simpa using congrArg re eq
  have nf := left_ne_zero_of_mul (fg.symm ▸ ne)
  have im0 : f*g.im = 0 := by simpa using congrArg im eq
  have rat : g = (g.re : Eisenstein) := by
    ext <;> simp [(mul_eq_zero.mp im0).resolve_left nf]
  have up := congrArg (r * ·) id
  rw [mul_add, mul_left_comm, hf, mul_neg, ← mul_assoc r, rat] at up
  refine ⟨g.re, -a.re, (r*b).re, fg, ?_⟩
  rw [neg_mul]
  simpa [hr] using congrArg re up

/-- One of the two coordinates must be an nth power, up to the indicated factors. -/
theorem sparse (S : Solution) :
    ∃ i d : ℕ, 0 < d ∧
      (if S.e = 0 then S.A.natAbs else S.B.natAbs) =
        3^(S.e * (S.n-2)) * (S.n^i * d^S.n) := by
  let y := -((-1)^S.e * star S.α)
  have cxy : IsCoprime S.α y := by
    rcases S.case_e with e|e
    · simpa [y,e] using S.coprime.neg_right
    · simpa [y,e] using S.coprime
  let m := if S.e = 0 then -S.A else S.B
  have hf : sqrtm3^S.e * (S.α-y) = -((3^S.e * m : ℤ) : Eisenstein) := by
    rcases S.case_e with e|e <;>
      ext <;> simp [e, m, A, B, y, sqrtm3] <;> ring
  have eq : sqrtm3^S.e * (S.α^S.n - y^S.n) =
      -(((3^S.e)^(S.n-1) * S.s^S.n : ℤ) : Eisenstein) := by
    unfold y
    push_cast
    rw [S.odd.neg_pow, mul_pow, pow_right_comm, S.odd.neg_one_pow, ← star_pow, sub_neg_eq_add,
      ← pow_mul]
    exact S.eqn
  have hr : (sqrtm3^S.e).re = 1 := by
    rcases S.case_e with e|e <;> rw [e] <;> decide
  obtain ⟨g,a,b,fact,id⟩ := project cxy hr
    (mul_ne_zero (by positivity) (pow_ne_zero _ S.ne)) hf eq
  have pn : Prime (S.n : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using S.prime)
  have large := S.five
  have nd : ¬(S.n : ℤ) ∣ 3 := by
    exact_mod_cast show ¬ S.n ∣ 3 from fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have dn : (3:ℤ)^S.e ≠ 0 := by positivity
  obtain ⟨i,d,pos,out⟩ :=
    extract pn S.odd dn (pn.coprime_iff_not_dvd.mpr nd).symm.pow_left S.ne
      (dvd_mul_right ..) fact id
  rw [show S.n-1 = S.n-2+1 by omega, pow_succ', mul_assoc, ← pow_mul] at out
  refine ⟨i,d.natAbs,by omega,?_⟩
  have := congrArg Int.natAbs (mul_left_cancel₀ dn out)
  by_cases h : S.e = 0 <;> simpa [m,h,Int.natAbs_mul,Int.natAbs_pow] using this

end Solution
end OAI.NumberTheory.Beal.TwoCubes
end

section
-- module Solutions.OAIQ852BL.Beal_TwoCubes_Sieve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.TwoCubes.Sieve

open Pair

set_option maxHeartbeats 0 in
theorem verified : checks = true := by decide +kernel

end OAI.NumberTheory.Beal.TwoCubes.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_TwoCubes_Finite
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Correctness and application of the split-modulus sieve;
see `OAI.NumberTheory.Beal.TwoCubes.Sieve` for background.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra

namespace Sieve

open Pair

private theorem pool_bit {i k len : ℕ} {f : ℕ → ℕ}
    (lt : i < len) (bit : (f i).testBit k) : (pool len f).testBit k := by
  apply unionBit (show i/32 < len/32+1 by omega)
  apply unionBit (show i%32 < 32 by omega)
  change (f (i%32 + 32*(i/32))).testBit k = true
  rwa [Nat.mod_add_div]

variable (S : Solution)

private theorem doubled :
    sqrtm3^S.e *
      (((S.A : Eisenstein) + S.B * sqrtm3)^S.n +
        (-1)^S.e * ((S.A : Eisenstein) - S.B * sqrtm3)^S.n) =
      (-1) * 3^(S.e*(S.n-1)) * (2 * S.s)^S.n := by
  rw [S.polar, S.polar', mul_pow, mul_pow, mul_left_comm ((-1)^S.e),
    ← mul_add, ← star_pow, mul_left_comm, S.eqn, mul_pow]
  ring

variable (q : Modulus)

private theorem residue (valid : q.valid) {a b t : ℕ}
    (ha : (a : ZMod q.p) = S.A) (hb : (b : ZMod q.p) = S.B)
    (ht : (t : ZMod q.p) = 2 * S.s) :
    q.lhs S.n S.e a b = q.target S.n S.e t := by
  simp only [Modulus.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  have root : (q.w : ZMod q.p)^2 + q.w + 1 = 0 := by
    simpa using congrArg (Nat.cast (R := ZMod q.p)) valid.2
  obtain ⟨f,hf⟩ := lift_omega root
  have fr : f sqrtm3 = 1 + 2*q.w := by rw [expand f sqrtm3, hf]; simp [sqrtm3]
  let D := q.p - 1
  let r := 1 + 2*q.w
  have d : (D : ZMod q.p) = -1 := by simp [D, Nat.cast_sub valid.1]
  change (r^S.e * ((a + b*r)^S.n + D^S.e * (a + D*(b*r))^S.n)) % q.p =
    (D * 3^(S.e*(S.n-1)) * t^S.n) % q.p
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  apply congrArg ZMod.val
  unfold r
  push_cast
  simpa [d, ha, hb, ht, fr, map_ofNat, sub_eq_add_neg] using congrArg f (doubled S)

private theorem pos (v : q.valid) : 0 < q.p :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp v).1

private theorem target_bit (v : q.valid) {a b : ℕ}
    (ha : (a : ZMod q.p) = S.A) (hb : (b : ZMod q.p) = S.B) :
    (q.targets S.n S.e).testBit (q.lhs S.n S.e a b) := by
  have : NeZero q.p := ⟨(pos q v).ne'⟩
  rw [residue S q v ha hb (ZMod.natCast_zmod_val _)]
  apply pool_bit (ZMod.val_lt _)
  exact show (1 <<< _).testBit _ = true from by
    rw [Nat.one_shiftLeft]
    exact Nat.testBit_two_pow_self

private theorem inserted {n i k : ℕ} (h : n.testBit i) :
    ((1 &&& (n >>> i)) <<< k).testBit k := by
  simpa [Nat.testBit_shiftLeft, Nat.testBit_shiftRight] using h

private theorem copied {p k L w : ℕ} (hp : 0 < p) (le : k ≤ L)
    (bit : w.testBit (k%p)) :
    (copies p (L / p + 1) (w &&& low p)).testBit k := by
  have lt : k < p * (L/p+1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div L p
    have := Nat.mod_lt L hp
    omega
  rw [copies_bit hp _ lt, Nat.testBit_and, bit, testBit_low (Nat.mod_lt k hp)]
  · rfl
  · refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [low_eq]
    exact Nat.sub_lt (by positivity) (by decide)

variable (ha : 0 ≤ S.A) (hb : 0 ≤ S.B)
include ha hb

private theorem mask_bit (v : q.valid) {L : ℕ} (le : freeCoord S ≤ L) :
    (q.mask S.n S.e L (sparseCoord S)).testBit (freeCoord S) := by
  have hp := pos q v
  apply copied hp le
  apply pool_bit (show freeCoord S % q.p < min (L+1) q.p from
    lt_min (Nat.lt_succ_of_le ((Nat.mod_le ..).trans le)) (Nat.mod_lt _ hp))
  apply inserted
  apply target_bit S q v
  · have eq : (S.A.natAbs : ZMod q.p) = S.A := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha]
    rcases S.case_e with e|e <;> simp [e,sparseCoord,freeCoord,eq]
  · have eq : (S.B.natAbs : ZMod q.p) = S.B := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb]
    rcases S.case_e with e|e <;> simp [e,sparseCoord,freeCoord,eq]

private theorem reject {L : ℕ} (fle : freeCoord S ≤ L) (sle : sparseCoord S ≤ L)
    {qs : List Modulus} (valid : ∀ q ∈ qs, Modulus.valid q)
    (ok : checkRow S.n S.e L qs (sparseCoord S)) : False := by
  have ne : freeCoord S ≠ sparseCoord S := by
    have := S.off_diag
    unfold freeCoord sparseCoord
    split <;> omega
  have init : (low (L+1) ^^^ (1 <<< sparseCoord S)).testBit (freeCoord S) := by
    rw [Nat.testBit_xor, testBit_low (Nat.lt_succ_of_le fle),
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [ne.symm]
  have bit := sift_bit (fun q h => mask_bit S q ha hb (valid q h) fle) init
  simp only [checkRow, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  rw [ok.resolve_left (not_lt.mpr sle)] at bit
  simp at bit

variable (small : S.α.norm ^ S.n ≤ 2^177)
include small

private theorem bounds {L : ℕ} (large : 4^S.n * 2^177 ≤ L^(2*S.n)) :
    freeCoord S ≤ L ∧ sparseCoord S ≤ L := by
  have pn := S.prime.pos
  have norm : 4*S.α.norm ≤ (L:ℤ)^2 := by
    apply le_of_pow_le_pow_left₀ pn.ne' (by positivity)
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans (by exact_mod_cast large)
  have a2 : S.A^2 ≤ 4*S.α.norm := by linarith only [S.circle, sq_nonneg S.B]
  have b2 : S.B^2 ≤ 4*S.α.norm := by
    linarith only [S.circle, sq_nonneg S.A, sq_nonneg S.B]
  have a := le_of_pow_le_pow_left₀ (by decide) (Int.natCast_nonneg L) (a2.trans norm)
  have b := le_of_pow_le_pow_left₀ (by decide) (Int.natCast_nonneg L) (b2.trans norm)
  unfold freeCoord sparseCoord
  split <;> omega

private theorem reject_check {L : ℕ} {qs : List Modulus} (ok : check S.n L qs) :
    False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨⟨large, capi⟩, capd⟩, valid⟩, rows⟩ := ok
  obtain ⟨fle,sle⟩ := bounds S ha hb small large
  obtain ⟨i,d,pos,sparse⟩ := S.sparse
  change sparseCoord S = _ at sparse
  have pn := S.prime.pos
  have le : S.n^i * d^S.n ≤ L := by
    rw [sparse] at sle
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) sle
  have ile : i < 9 := by
    by_contra! ge
    apply capi.not_ge
    calc
      _ ≤ S.n^i := Nat.pow_le_pow_right pn ge
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (pow_pos pos _)).trans le
  have dle : d < 16 := by
    by_contra! ge
    apply capd.not_ge
    calc
      _ ≤ d^S.n := Nat.pow_le_pow_left ge _
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (pow_pos pn _)).trans le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply reject S ha hb fle sle valid
  rw [sparse]
  exact rows S.e (by simpa using S.case_e) i ile d (by omega)

/-- The normalized Eisenstein equation is impossible in the given range. -/
theorem impossible : False := by
  have lt : S.n < 64 := by
    by_contra! ge
    have : (7:ℤ)^64 ≤ 2^177 :=
      (pow_le_pow_right₀ (by decide) ge).trans
        ((pow_le_pow_left₀ (by decide) S.big _).trans small)
    exact (by decide : ¬ (7:ℤ)^64 ≤ 2^177) this
  have ok := (List.all_eq_true.mp verified) S.n (List.mem_range.mpr lt)
  simp only [decide_eq_true (And.intro S.five S.prime), Bool.not_true, Bool.false_or] at ok
  exact reject_check S ha hb small ok

end Sieve
end OAI.NumberTheory.Beal.TwoCubes
end

section
-- module Solutions.OAIQ852BL.Beal_TwoCubes_Height
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.TwoCubes

open Eisenstein QuadraticAlgebra
open Cyclic Cyclic.Fiber Real

variable {K : Type*} [Field K]

private lemma root (f : Eisenstein →+* K) : Shape.hex.Root (f ω) := by
  simp [Shape.Root, Shape.e, ← map_pow, omega_sq]

private lemma switch (f g : Eisenstein →+* K) (ne : g ω ≠ f ω) (z : Eisenstein) :
    g z = f (star z) := by
  have e := ((root f).cases (root g)).resolve_left ne
  rw [expand g z, expand f (star z), e]
  simp [Shape.e]
  ring

private lemma options (f g : Eisenstein →+* K) :
    g = f ∨ ∀ z, g z = f (star z) := by
  by_cases eq : g ω = f ω
  · exact .inl (RingHom.ext fun z => by rw [expand g z, expand f z, eq])
  · exact .inr (switch f g eq)

namespace Solution

variable (S : Solution)

private lemma star_num (i : Bool) : star (S.num i) = (-1)^S.e * S.num (!i) := by
  rcases S.case_e with e|e <;> cases i <;> simp [num, Z, e]

private lemma star_Y : star S.Y = (-1)^S.e * S.Y := by
  rw [Y, star_add, add_comm, mul_add]
  exact congrArg₂ _ (S.star_num false) (S.star_num true)

private lemma complement (i : Bool) : S.num i - S.Y = -S.num (!i) := by
  cases i <;> simp [num, Y]

private lemma numerator [CharZero K] (f : Eisenstein →+* K) (i : Bool) : f (S.num i) ≠ 0 := by
  have ne : f S.X * f S.Z ≠ 0 := by
    rw [← map_mul, S.prod, map_intCast]
    exact_mod_cast (mul_ne_zero (pow_ne_zero _ (by decide : (-1:ℤ) ≠ 0))
      (pow_ne_zero _ S.q_pos.ne'))
  cases i
  · exact right_ne_zero_of_mul ne
  · exact left_ne_zero_of_mul ne

private lemma family (f : Eisenstein →+* Qbar) :
    four.Family (fun i => f (S.num i)) (fun _ => f S.Y) := by
  refine ⟨S.numerator f, fun i => ?_, fun i => ?_, nofun, ?_⟩
  · suffices f (sqrtm3^S.e) * f S.Y ≠ 0 from right_ne_zero_of_mul this
    rw [← map_mul, S.equation]
    simp [map_ofNat,S.ne]
  · rw [Ne, ← sub_eq_zero, ← map_sub, S.complement, map_neg, neg_eq_zero]
    exact S.numerator f _
  · intro σ i
    rw [map_div₀, ← RingHom.comp_apply, ← RingHom.comp_apply]
    rcases options f (σ.comp f) with eq|sw
    · exact ⟨i,by rw [eq]⟩
    · refine ⟨!i,?_⟩
      rw [sw, sw, S.star_num, S.star_Y, map_mul, map_mul,
        mul_div_mul_left _ _ (by simp)]

private lemma arch_bound (f : Eisenstein →+* ℂ) (i : Bool) :
    four.arch (f (S.num i)) (f S.Y) ≤ overhead + S.height / 2 := by
  let x := ‖f S.X‖
  have xp : 0 < x := norm_pos_iff.mpr (S.numerator f true)
  have eq : ‖f S.Z‖ = x := by
    have sw := switch f ((starRingEnd ℂ).comp f) (root f).conj_ne S.X
    simp [Z, ← sw, x]
  have mag : ‖f (S.num i)‖ = x := by cases i; exact eq; rfl
  have prod : x * x = (S.α.norm : ℝ)^S.n := calc
    _ = ‖f S.X‖ * ‖f S.Z‖ := by rw [eq]
    _ = _ := by
      rw [← norm_mul, ← map_mul, S.prod, map_intCast]
      push_cast
      have qp : 0 ≤ (S.α.norm : ℝ) := by exact_mod_cast S.q_pos.le
      simp [abs_of_nonneg qp]
  have hx : S.height = log x := by
    rw [height, ← log_pow, ← prod, log_mul xp.ne' xp.ne']
    ring
  rw [arch, mag, show 2 / four.d = 1/2 from by norm_num [d_four], ← sqrt_eq_rpow,
    ← sqrt_eq_rpow, overhead, hx, ← log_sqrt xp.le, ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [add_mul, one_mul, ← sqrt_mul (by norm_num)]
  gcongr
  rw [Y, map_add, two_mul]
  exact (norm_add_le ..).trans_eq (by rw [eq])

section finite

open Shape

variable {p : ℕ} [Fact p.Prime] {a b : Eisenstein} {x y : ℝ}
  {f : Eisenstein →+* PadicAlgCl p}

private lemma basic (f : Eisenstein →+* PadicAlgCl p) (a : Eisenstein) :
    JBound (f a) 0 (-hex.vd p) := by
  have int (z : ℤ) : JBound (z : PadicAlgCl p) 0 (-hex.vd p) :=
    (JBound.intCast z).mono le_rfl (neg_nonpos.mpr (hex.vd_nonneg p))
  rw [expand f a]
  exact (int a.re).add (by simpa using (int a.im).mul (root f).jet.bound)

private lemma cop (c : IsCoprime a b)
    (ha : VExact p (f a) x) (hb : VExact p (f b) y) : min x y = 0 := by
  obtain ⟨u,v,eq⟩ := c
  have le := ((basic f u).val.mul ha.bound).add_min ((basic f v).val.mul hb.bound)
  rw [zero_add, zero_add, ← map_mul, ← map_mul, ← map_add, eq, map_one] at le
  exact le_antisymm (VExact.one.bound_iff.mp le) (le_min
    (ha.bound_iff.mp (basic f a).val)
    (hb.bound_iff.mp (basic f b).val))

private lemma unit_pays (ha : VExact p (f a) 0) :
    four.Pays (f a) 0 (hex.vd p) := by
  have jet := (basic f a).exact ha
  exact ⟨le_rfl, jet.mono (by linarith only [hex.vd_le p]), by simpa using jet⟩

private lemma pays (jet : JExact (f a) x (x-1)) (ok : x = 0 ∨ 1 ≤ hex.vd p + x/4) :
    four.Pays (f a) x (hex.vd p) := by
  rcases ok with rfl | le
  · exact unit_pays jet.val
  · refine ⟨jet.val.bound_iff.mp (basic f a).val, jet, jet.mono ?_⟩
    rw [d_four]
    gcongr

private lemma pays_split (c : IsCoprime a b) {v : ℝ}
    (prod : JExact (f a * f b) v (v-1)) (big : v = 0 ∨ 5 ≤ v)
    (ha : VExact p (f a) x) (hb : VExact p (f b) y) :
    four.Pays (f a) x (hex.vd p) ∧ (x = 0 ∨ 5 ≤ x) := by
  have min0 := cop c ha hb
  rcases le_total x y with le|le
  · obtain rfl := (min_eq_left le).symm.trans min0
    exact ⟨unit_pays ha, .inl rfl⟩
  obtain rfl := (min_eq_right le).symm.trans min0
  obtain rfl : v = x := by simpa using prod.val.unique (ha.mul hb)
  have jet := prod.div_loss (unit_pays hb).one
  rw [mul_div_cancel_right₀ _ hb.ne, sub_zero] at jet
  refine ⟨pays jet (big.imp_right ?_), big⟩
  intro ge; linarith only [ge, hex.vd_nonneg p]

private lemma order_big {k : ℕ} : (S.n : ℝ) * k = 0 ∨ 5 ≤ (S.n : ℝ) * k := by
  by_cases h : k = 0
  · simp [h]
  · right; exact_mod_cast S.five.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))

omit [Fact p.Prime] in
private lemma paid {k : ℕ}
    (hx : x = (S.e * (S.n-1) : ℕ) * (2 * hex.vd p) +
      (S.n : ℝ) * k - S.e * hex.vd p) :
    x = 0 ∨ 1 ≤ hex.vd p + x/4 := by
  have sn : (4:ℝ) ≤ (S.n-1 : ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt S.five
  by_cases z : S.e = 0 ∨ hex.vd p = 0
  · have eq : x = (S.n : ℝ) * k := by rcases z with e|e <;> simp [hx, e]
    rw [eq]
    exact (S.order_big (k := k)).imp_right fun ge => by
      linarith only [ge, hex.vd_nonneg p]
  push Not at z
  have e := S.case_e.resolve_left z.1
  have vd : hex.vd p = 1/2 := by
    have ne := z.2
    simp only [Shape.vd, wild] at ne ⊢
    split <;> simp_all only [ite_false, if_false, zero_div, ne_eq, not_true_eq_false]
  right
  rw [hx, e, vd, one_mul, Nat.cast_one]
  linarith only [sn, show 0 ≤ (S.n : ℝ) * k from by positivity]

private lemma pays_Y (f : Eisenstein →+* PadicAlgCl p) :
    ∃ y, four.Pays (f S.Y) y (hex.vd p) := by
  have rho : JExact (f sqrtm3) (hex.vd p) (hex.vd p - 1) := by
    rw [show f sqrtm3 = hex.det (f ω) by
      rw [show sqrtm3 = ω + (ω + 1) from by decide]
      simp [det, vel, Shape.e]]
    exact (root f).jet_det
  have three := (rho.pow_loss 2).neg
  rw [← map_pow, sqrtm3_sq, map_neg, neg_neg, Nat.cast_ofNat] at three
  have d := rho.pow_loss S.e
  rw [← map_pow] at d
  have sjet := JExact.intCast (p := p) S.ne
  rw [← map_intCast f] at sjet
  have jet := ((three.pow_loss (S.e*(S.n-1))).mul_loss (sjet.pow_loss S.n)).neg.div_loss d
  rw [← map_pow, ← map_pow, ← map_mul, ← map_neg, ← S.equation, map_mul,
    mul_div_cancel_left₀ _ d.val.ne] at jet
  exact ⟨_, pays jet (S.paid rfl)⟩

private lemma finite_bound (f : Eisenstein →+* PadicAlgCl p) (j : ℝ) :
    ∃ u : Bool → ℝ,
      (∀ i, four.Input 5 j (f (S.num i)) (f S.Y) (u i)) ∧
      2 * (j * ((S.n : ℝ) * padicValInt p S.α.norm / 2) - hex.vd p) ≤ ∑ i, u i := by
  choose v hv using fun i => VExact.exists (p := p) (S.numerator f i)
  let w := (S.n : ℝ) * padicValInt p S.α.norm
  have prod : JExact (f S.X * f S.Z) w (w-1) := by
    have pos := (JExact.intCast (p := p) S.q_pos.ne').pow_loss S.n
    rw [← map_mul, S.prod, map_intCast]
    rcases S.case_e with e|e
    · simpa [e] using pos
    · simpa [e] using pos.neg
  have both (i : Bool) :
      four.Pays (f (S.num i)) (v i) (hex.vd p) ∧ (v i = 0 ∨ 5 ≤ v i) := by
    cases i
    · rw [mul_comm] at prod
      exact pays_split S.cop_XZ.symm prod S.order_big (hv false) (hv true)
    · exact pays_split S.cop_XZ prod S.order_big (hv true) (hv false)
  obtain ⟨y,pay⟩ := S.pays_Y f
  refine ⟨fun i => j * v (!i) - hex.vd p, ?_, ?_⟩
  · intro i
    refine .mk (both i).1 pay (cop ?_ (hv i) pay.one.val) ?_ (both (!i)).2
      (hex.vd_nonneg p) le_rfl
    · cases i
      · simpa [num,Y] using S.cop_XZ.symm.add_mul_left_right 1
      · rw [Y, add_comm]; simpa [num] using S.cop_XZ.add_mul_left_right 1
    · rw [← map_sub, S.complement, map_neg]
      exact (both (!i)).1.one.neg
  · have eq := prod.val.unique ((hv true).mul (hv false))
    unfold w at eq
    rw [Fintype.sum_bool, eq, Bool.not_true, Bool.not_false]
    exact le_of_eq (by ring)

end finite

open Shape

private lemma prime_sum (j : ℝ) :
    HasPrimeSum (fun p => j * ((S.n : ℝ) * padicValInt p.val S.α.norm / 2) - hex.vd p.val)
      (j * S.height - log 3 / 2) := by
  have qsum := HasPrimeSum.factorization S.α.norm.natAbs
  have eq : (S.α.norm.natAbs : ℝ) = S.α.norm := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg S.q_pos.le]
  rw [eq] at qsum
  refine ((((qsum.const_mul S.n).div_const 2).const_mul j).sub
      (HasPrimeSum.three.div_const 2)).congr ?_
  intro p
  rw [Nat.factorization_def _ p.property]
  rfl

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma valid : four.Valid 5 0.56758 := by
  constructor <;> simp [unitGain, Fiber.q, minM, Fiber.s, score, weightLog, same, cap] <;>
    first
      | exact
          (@OAI.NumberTheory.Beal.Numerics.P.le (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.minM.q852aux_1)) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) (@Eq.refl Bool Bool.true))
      | exact
          (@OAI.NumberTheory.Beal.Numerics.P.le (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 56758) Bool.true (nat_lit 5)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real (@GroupWithZero.toDivInvMonoid Real (@CommGroupWithZero.toGroupWithZero Real (@Semifield.toCommGroupWithZero Real (@Field.toSemifield Real Real.instField)))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 56758)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 56758)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 6)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 6))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 56758) Bool.true (nat_lit 5)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 6) (@instOfNatAtLeastTwo Real (nat_lit 6) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.cap.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 6)) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true))
      | exact
          (@OAI.NumberTheory.Beal.Numerics.P.le (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 56758) Bool.true (nat_lit 5))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3)
    (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 113516)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 113516)) (nat_lit 100000)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 38123912923586305818811738570806520800642428545687624607713754718748473269395158080507026801800407330408774088479594316215963343550510083037035900185923910285137474816474745765825915463661102719417871592553536940165985322682556293840896)) (nat_lit 33584071372648935685142724294433537985688520280736487998871369231954044706399329445916997716412734610922628067970746132038144404058966064278254652852166343236638150352644744130851463515080287252109894381777630667887601126873067616731136)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 45337228500473023906903690932363425604020399321317966953895066127468320998909035072344953593385115150022962387209683797524822085548685599497503798155095911116386862136234753611555978679087255820165344322148052080979212185726087841447936)) (nat_lit 39938416627113315212795264186982043349297224665326505826692820219731558692614379864144432402904920223130020213199507178793142666607533769933883063979739920708960743232792223837880106364838410418965326073735890376459643781805482149150720))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast)
    (nat_lit 56758) Bool.true (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 56758)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 56758)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 56758) Bool.true (nat_lit 5))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real
    (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4)
    (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54154576640370214458330980379200026844251296855701836469418624326033975654398441703522435072)) (nat_lit 74900901524127882021063663305108559535112606043917587490756703349936655032137048058971029504)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54154576640370214458330980379368752037401061559143285760449790292759031881904165084173697024)) (nat_lit 74900901524127882021063663305087669340537239170335541983556268236103866393217871752112111616))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 184805253960323208363359134709714481261521405655845194652756620407010189374567768618517323931879997333903682221358409772285563666814625080410112)) (nat_lit 448380068720941553506501237001435010618733001011659541373352737360555389591276414920745886905617977635750739388670211324829633611659034476150784)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 219771722899501154511273150409624257629125694096216408069306228384974850536730084093855022396247152314259998012146927562508155054630797905494016)) (nat_lit 533216767948352717010816342015249441324473675423968356324873677079105040371699687726417732127492936716371026048732044426654263200622644738129920))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6769322080046276807291372547400003355531412106962729558677328040754246956799805212940304384)) (nat_lit 5761607809548298617004897177316043041162508157224429806981284873072050387087465235305463808))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6769322080046276807291372547421094004675132694892910720056223786594878985238020635521712128)) (nat_lit 5761607809548298617004897177314436103118249166948887844888943710469528184093682442470162432))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat
    (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3384661040023138403645686273700001677765706053481364779338664020377123478399902606470152192)) (nat_lit 5761607809548298617004897177316043041162508157224429806981284873072050387087465235305463808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3384661040023138403645686273710547002337566347446455360028111893297439492619010317760856064)) (nat_lit 5761607809548298617004897177314436103118249166948887844888943710469528184093682442470162432))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9146268849571437020650583451016044718928214210705794586319948893449173865487367841775616000)) (nat_lit 5761607809548298617004897177316043041162508157224429806981284873072050387087465235305463808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9146268849571437020650583451024983105455815514395343204917055603766967676712692760231018496)) (nat_lit 5761607809548298617004897177314436103118249166948887844888943710469528184093682442470162432))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat
    (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7363915224921120748492055099380264976205897566095953153228800))
    (nat_lit 4545107152168721832283315805900152840557208090982893179895808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7363915224921120748492055099381532626806125795497449856434176)) (nat_lit 4545107152168721832283315805898885189956979861581396476690432))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1242038857076794785621745717070)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1242038857076794785621745717071)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100675)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100676)) (nat_lit 1267650600228229401496703205376))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376)))
    (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100675)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100676)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))
    (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 24)) (nat_lit 25)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 24)) (nat_lit 25))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 5))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 5))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 5))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1242038857076794785621745717070)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1242038857076794785621745717071)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) OAI.NumberTheory.Beal.Numerics.P.one)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21)
    (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 23100656745040401045419891838714310157690175706980649331594577550876273671820971077314665491484999666737960277669801221535695458351828135051264)) (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 27471465362437644313909143801203032203640711762027051008663278548121856317091260511731877799530894039282499751518365945313519381828849738186752)) (nat_lit 41016674457565593616216641693480726255728744263382181255759513621469618490130745209724440932884072055105463542210157263588789476970972672163840))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real
    (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 11550328372520200522709945919357155078845087853490324665797288775438136835910485538657332745742499833368980138834900610767847729175914067525632))
    (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13735732681218822156954571900601516101820355881013525504331639274060928158545630255865938899765447019641249875759182972656759690914424869093376)) (nat_lit 41016674457565593616216641693480726255728744263382181255759513621469618490130745209724440932884072055105463542210157263588789476970972672163840))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real
    (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 46041102889515704638594656457929078972593780239002597079132114726250089881393286686407016353866959651503652399501839943447050314688147488768000)) (nat_lit 34490774516995504115884710538571923893748692385512272413334825950811953045482801147749683608124459818134672260666939332679202585512233421242368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 54752407138784415773171213594082242357549100144395706760091152895530546648676375465590379832649519074746713417969340236245549167885397541257216)) (nat_lit 41016674457565593616216641693480726255728744263382181255759513621469618490130745209724440932884072055105463542210157263588789476970972672163840))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)))
    (@OAI.NumberTheory.Beal.Numerics.P.mul (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.sqrt (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat
    (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 37068971415174493953491272490609300059936219915894840518666972216905866540375990780032611132645572691322365542400))
    (nat_lit 27208423607250879603838054280032137443700692290989136602702931711613066635112366924430323541963474453144553914368)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 44082684552757994320391154997131759126746343898553121518274004977545033961503672424699549185274917598147165290496)) (nat_lit 32356450941750747550802586920481041542432193220672147006378700254611351289219652388905189174576867086796943523840))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1242038857076794785621745717070)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1242038857076794785621745717071)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.mul (Real.exp (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5033867213696985713397871829280066530202891582314998)) (nat_lit 5986310706507378352962293074805895248510699696029696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5986310706507378352962293074805895248510699696029696)) (nat_lit 7118963284795540288163096489619554862853043850696120))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7363915224921120748492055099380264976205897566095953153228800)) (nat_lit 4545107152168721832283315805900152840557208090982893179895808)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 7363915224921120748492055099381532626806125795497449856434176)) (nat_lit 4545107152168721832283315805898885189956979861581396476690432))) (@OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 818323753292969962226)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 818323753292969962225)) (nat_lit 4722366482869645213696))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@Neg.neg Real Real.instNeg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 818323753292969962226)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 818323753292969962225)) (nat_lit 2361183241434822606848))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.neg (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 2361183241434822606848))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.weightLog.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 5986310706507378352962293074805895248510699696029695) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.sqrt (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100675)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100676)) (nat_lit 1267650600228229401496703205376))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100675)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5809104830302066066028452100676)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8))
    (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046557)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3585457342386312954798844046558)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 24)) (nat_lit 25)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 24)) (nat_lit 25))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
    (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 5))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 6)) (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6)) (nat_lit 5))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.vd.q852aux_1)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 5)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 5))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real
    (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 5)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 5)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1242038857076794785621745717070)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1242038857076794785621745717071)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) OAI.NumberTheory.Beal.Numerics.P.one)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real
    (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma enough :
    overhead + four.expense 2 + log 3 / 2 ≤ 0.06758 * (177 * log 2 / 2) := by
  simp [overhead, expense, Fiber.s, delta, Shape.e, d_four, budget, Fiber.q, totalLoss]
  exact (@OAI.NumberTheory.Beal.Numerics.P.le (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))))))
    (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 6758) Bool.true (nat_lit 5)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 325259410283516932470458127290268847346909796275075780003625409316136311497289061425265050677723076959602848643122771959599296701874272035164945010940151322211519746210267136)) (nat_lit 78498418436288060126624335284555992931071961384661960910225091045108982577756696123391435883695302364862542200639887973915228160302435686757277832429800077707907422801100800)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 325259410283516932471337851016140935474475841006098197275783631866010385159462695980440886635506833246227727480435358701833597498233553804248672148636858021594601787999911936)) (nat_lit 78498418436288060126624335284555992931071961384661960910225091045108982577756696123391435883695302364862542200639887973915228160302435686757277832429800077707907422801100800))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 978851050681438707836025516)) (nat_lit 236118324143482260684800000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 978851050681438707837221682))
    (nat_lit 236118324143482260684800000))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat
    (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (Real.log (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 119490830599199961446481197210688653841749743592585018001495511775568167864462623648942305196284646788696666959848403054996599533412187918740244117061632)) (nat_lit 33245373361445190867321457858405303889700270780124876768189677957226358869734975948033211875184964096063692885670531971187362761794148523197867858329600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 119490830599199961446825614774255223812587999729521541680281756693525007579659581659346777686863626846558663780606651643213384847898799768678374500728832)) (nat_lit 33245373361445190867321457858405303889700270780124876768189677957226358869734975948033211875184964096063692885670531971187362761794148523197867858329600)))
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 2361183241434822606848))) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
    (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))))
    (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1040542271556920645686)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1040542271556920645687)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 76393254911477066319124316829881319460492863110328804530791919937240522983705218263421679369829542834623723432445352088738272903168)) (nat_lit 28159926580914525917593269057703193863026314046785637091575183240617247657400885233999740061995167590051629486326755026388018790400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 76393254911477066319392197468228959813049006990900088285476958727975378218957768639862071961756677860206301599448614768927852986368)) (nat_lit 28159926580914525917593269057703193863026314046785637091575183240617247657400885233999740061995167590051629486326755026388018790400))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3060379271421385878896125228654)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 3060379271421385878896125228655)) (nat_lit 1267650600228229401496703205376))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Beal.Numerics.P.add (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1792728671193156477399422023278)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1792728671193156477399422023279)) (nat_lit 1267650600228229401496703205376))) OAI.NumberTheory.Beal.Numerics.P.one (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1792728671193156477399422023278)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1792728671193156477399422023279)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1040542271556920645686)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1040542271556920645687)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.add (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real
    (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 48174390025384264641853974581292912600052503411776746608872098801132434240743541001538308408504013848976556032)) (nat_lit 23852385606296743720752537311141704184284275887350123686870923929623997911320242003928192952345307140168089600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 48174390025384264642060674551425730173198334158662769020538850888807581885804733841934527824449848033182482432)) (nat_lit 23852385606296743720752537311141704184284275887350123686870923929623997911320242003928192952345307140168089600))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)))) (@Max.max Real Real.instMax (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 26801118725138528030684497712314253657360531344561152175525372097179647151251924365344768)) (nat_lit 20203756479147582337562403830964596629081031126142251021018849061284604566134168381030400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat
    (nat_lit 26801118725138528030842466149817089437407408386086657824003714740280470818133390831648768)) (nat_lit 20203756479147582337562403830964596629081031126142251021018849061284604566134168381030400))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2535301200456458802993406410752)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2535301200456458802993406410752)) (nat_lit 1267650600228229401496703205376))) (Real.sqrt (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1))) (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Shape.delta.q852aux_1)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2535301200456458802993406410752)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2535301200456458802993406410752)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135)
    (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.max (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real
    (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 0)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 26801118725138528030684497712314253657360531344561152175525372097179647151251924365344768)) (nat_lit 20203756479147582337562403830964596629081031126142251021018849061284604566134168381030400)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 26801118725138528030842466149817089437407408386086657824003714740280470818133390831648768))
    (nat_lit 20203756479147582337562403830964596629081031126142251021018849061284604566134168381030400))) OAI.NumberTheory.Beal.Numerics.P.zero (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real
    (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2454971259878909886678)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2454971259878909886680)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 12884566965112424321132995574209465645454538881431935625850538426367)) (nat_lit 17113247396140542838411679498596445251820453002589230578825533849600)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.negSucc (nat_lit 12884566965112424321028182071776371716689321005550488326772430471167)) (nat_lit 17113247396140542838411679498596445251820453002589230578825533849600))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 4)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2))) (nat_lit 72) (nat_lit 1532495540865888858358347027150309183618739122183602175) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2454971259878909886678)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2454971259878909886680)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real
    (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 483) Bool.true (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 697724179582463975883954164040113649208382491210740480698767900672)) (nat_lit 171132473961405428384116794985964452518204530025892305788255338496)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 697724179582463975885002299064444588496034669969554953689548980224)) (nat_lit 171132473961405428384116794985964452518204530025892305788255338496))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 483)) (nat_lit 100))) (@OAI.NumberTheory.Beal.Numerics.P.add (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))
    (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2278732838367019982110)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2278732838367019982112)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 311209067140033661476434986553062205232775168)) (nat_lit 144954843790449050419982168772214349788872704)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 311209067140033661477077228394732476981837824)) (nat_lit 144954843790449050419982168772214349788872704)))
    (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1)) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991055)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991056)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991055)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991056)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.budget.q852aux_1))
    (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
    (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 155604533570016830738217493276531102616387584)) (nat_lit 144954843790449050419982168772214349788872704)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 155604533570016830738538614197366238490918912)) (nat_lit 144954843790449050419982168772214349788872704))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real
    (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))))) (Real.log (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 191413558422829678497240)) (nat_lit 122781528554610775556096)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 191413558422829678497408)) (nat_lit 122781528554610775556096))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 573186459104688517980)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 573186459104688517981)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (Real.log (@HDiv.hDiv Real Real Real
    (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 168)) (nat_lit 104)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 168)) (nat_lit 104))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991055)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991056)) (nat_lit 1180591620717411303424))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3))
    (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
    (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8))
    (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true))
    (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991055)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1139366419183509991056)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 13)) (nat_lit 8))) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OAI.NumberTheory.Beal.Numerics.P.sub (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 8))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@OfNat.ofNat Real (nat_lit 21) (@instOfNatAtLeastTwo Real (nat_lit 21) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_3)) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.q.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 21)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 8)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 21)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 8)) (@Eq.refl Bool Bool.true)) OAI.NumberTheory.Beal.Numerics.P.one) (nat_lit 72) (nat_lit 23945242826029513411849172299223580994042798784118783) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 573186459104688517980)) (nat_lit 1180591620717411303424))
    (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 573186459104688517981)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 483) Bool.true (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast OAI.NumberTheory.Beal.Cyclic.Fiber.totalLoss.q852aux_2)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)))) (@OAI.NumberTheory.Beal.Numerics.P.div (Real.log (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 3) (@instOfNatAtLeastTwo Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 3)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136872)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1297012462418748136874)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2))
    (@Eq.refl Bool Bool.true))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfScientific.ofScientific Real (@NNRatCast.toOfScientific Real Real.instNNRatCast) (nat_lit 6758) Bool.true (nat_lit 5)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6758)) (nat_lit 100000)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 6758)) (nat_lit 100000))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314002)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk
    (Int.ofNat (nat_lit 144843304332855683314179)) (nat_lit 2361183241434822606848))) (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 6758) Bool.true (nat_lit 5)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314002)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314179)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)))
    (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 177)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 177)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 177)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma small_height (global : Global Shape.Local) :
    S.height ≤ 177 * log 2 / 2 := by
  by_contra! ge
  have big : 9 ≤ overhead + S.height / 2 := by
    have : 9 ≤ overhead + (177 * log 2 / 2) / 2 := by unfold overhead; exact (@OAI.NumberTheory.Beal.Numerics.P.le (@OfNat.ofNat Real (nat_lit 9) (@instOfNatAtLeastTwo Real (nat_lit 9) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 9)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 175914613359600780761986896191821658460258304)) (nat_lit 5575186299632655785383929568162090376495104)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 175914613359600780762200583275171509906178048)) (nat_lit 5575186299632655785383929568162090376495104))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 9)) (@OAI.NumberTheory.Beal.Numerics.P.add (Real.log (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1040542271556920645686)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1040542271556920645687)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314002)) (nat_lit 4722366482869645213696)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314179)) (nat_lit 4722366482869645213696))) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3060379271421385878896125228654)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 3060379271421385878896125228655)) (nat_lit 1267650600228229401496703205376))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OAI.NumberTheory.Beal.Numerics.P.add (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (Real.sqrt (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1792728671193156477399422023278)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1792728671193156477399422023279)) (nat_lit 1267650600228229401496703205376))) OAI.NumberTheory.Beal.Numerics.P.one (@OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1792728671193156477399422023278)) (nat_lit 1267650600228229401496703205376)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1792728671193156477399422023279)) (nat_lit 1267650600228229401496703205376))) (@Eq.refl Bool Bool.true))) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1040542271556920645686)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 1040542271556920645687)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true)) (@OAI.NumberTheory.Beal.Numerics.P.div (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314002)) (nat_lit 2361183241434822606848)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314179)) (nat_lit 2361183241434822606848))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.div (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314002)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 144843304332855683314179)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OAI.NumberTheory.Beal.Numerics.P.mul (@OfNat.ofNat Real (nat_lit 177) (@instOfNatAtLeastTwo Real (nat_lit 177) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 176) (instOfNatNat (nat_lit 176))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 175) (instOfNatNat (nat_lit 175))))))) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 177)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 177)) (nat_lit 1))) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 177)) (@OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 2)) (nat_lit 1))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72) (nat_lit 95780971304118053647396689196894323976171195136475135) (OAI.NumberTheory.Beal.Numerics.I.mk (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962226)) (nat_lit 1180591620717411303424)) (OAI.NumberTheory.Beal.Numerics.Q.mk (Int.ofNat (nat_lit 818323753292969962227)) (nat_lit 1180591620717411303424))) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (@Eq.refl Bool Bool.true))) (@Eq.refl Bool Bool.true))
    linarith only [ge, this]
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  simp [Root, Shape.e] at hw
  obtain ⟨f,-⟩ := lift_omega hw
  have h := bound global valid (S.family f) (S.prime_sum _) big
    (fun σ i => S.arch_bound (σ.comp f) i)
    (fun p σ => by
      rw [Fintype.card_bool, Nat.cast_ofNat]
      exact S.finite_bound (σ.comp f) _)
  rw [Fintype.card_bool] at h
  linarith only [h, ge, enough]

/-- Applying the degree-four cyclic inequality to the Eisenstein equation. -/
theorem bound_norm (global : Global Shape.Local) :
    S.α.norm ^ S.n ≤ 2 ^ 177 := by
  have h := S.small_height global
  unfold height at h
  have qp : (0:ℝ) < S.α.norm := by exact_mod_cast S.q_pos
  have le : (S.α.norm : ℝ) ^ S.n ≤ 2 ^ 177 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    linarith only [h]
  exact_mod_cast le

end Solution
end OAI.NumberTheory.Beal.TwoCubes
end
end

section
-- module Solutions.OAIQ852BL.Beal_TwoCubes_Main
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open TwoCubes Cyclic

private theorem exclude (global : Global Shape.Local)
    {k : ℕ} (hp : k.Prime) (hk : 5 ≤ k)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (hc : IsCoprime x y) (eq : x^3 + y^3 = z^k) : False := by
  obtain ⟨S⟩ := exists_solution hp hk hx hy hz hc eq
  obtain ⟨T,a,b⟩ := S.normalized
  exact Sieve.impossible T a b (T.bound_norm global)

-- Compare the permutations in `exclude333` in `OAI.NumberTheory.Beal.SmallSignatures`.
theorem exclude33k_q852_oai (global : Global Shape.Local)
    ⦃k : ℕ⦄ (hp : k.Prime) (hk : 5 ≤ k) : Exclude 3 3 k := by
  intro a b c h
  have odd3 : Odd 3 := by decide
  have a0 : (a:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (odd3.pow_pos_iff.mp h.a_pos).ne'
  have b0 : (b:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (odd3.pow_pos_iff.mp h.b_pos).ne'
  have cp : 0 < (c:ℤ) := Nat.cast_pos.mpr
    ((hp.odd_of_ne_two (by omega)).pow_pos_iff.mp h.c_pos)
  have ab := h.ab
  rw [Nat.coprime_pow_left_iff odd3.pos, Nat.coprime_pow_right_iff odd3.pos] at ab
  rcases h.eqn with e | e | e
  · apply exclude global hp hk a0 (neg_ne_zero.mpr b0) cp ab.isCoprime.neg_right
    rw [odd3.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add']
    exact_mod_cast e
  · apply exclude global hp hk b0 (neg_ne_zero.mpr a0) cp ab.isCoprime.symm.neg_right
    rw [odd3.neg_pow, ← sub_eq_add_neg, sub_eq_iff_eq_add']
    exact_mod_cast e
  · exact exclude global hp hk a0 b0 cp ab.isCoprime (by exact_mod_cast e.symm)

end OAI.NumberTheory.Beal
end

theorem solution : type_of% @OAI.NumberTheory.Beal.exclude33k_q852_oai := @OAI.NumberTheory.Beal.exclude33k_q852_oai
