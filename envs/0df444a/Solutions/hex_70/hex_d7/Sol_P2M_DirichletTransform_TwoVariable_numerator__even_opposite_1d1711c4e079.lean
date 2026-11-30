-- Prove2me | solution 1 for P2M_DirichletTransform_TwoVariable_numerator__even_opposite_1d1711c4e079
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:59:10.134164+00:00
-- url     : https://prove2.me/submissions/2a17e587-642c-462f-9540-5991588dc731

import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
import Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial
import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
import Mathlib
import Mathlib.Tactic

section P2MCarlPrelude

namespace P2MCarl
open DirichletTransform.TwoVariable Finset Polynomial

local notation "N" => carlsonRPolynomialNumerator₂

lemma pocL (a : ℂ) (i : ℕ) : (ascPochhammer ℂ (i+1)).eval a = a * (ascPochhammer ℂ i).eval (a+1) := by
  rw [ascPochhammer_succ_left]; simp [eval_comp]

lemma pocR (a : ℂ) (i : ℕ) : (ascPochhammer ℂ i).eval (a+1) * a = (ascPochhammer ℂ i).eval a * (a + i) := by
  rw [mul_comm, ← pocL, ascPochhammer_succ_eval]

lemma zero_right (n : ℕ) (p q x : ℂ) : N n p q x 0 = (ascPochhammer ℂ n).eval p * x ^ n := by
  unfold carlsonRPolynomialNumerator₂
  rw [Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ h hne
    rw [HasAntidiagonal.mem_antidiagonal] at h
    have : j ≠ 0 := by
      intro hj; apply hne; simp only [hj, add_zero] at h; rw [h, hj]
    simp [zero_pow this]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

lemma smul' (n : ℕ) (p q c x y : ℂ) : N n p q (c * x) (c * y) = c ^ n * N n p q x y := by
  unfold carlsonRPolynomialNumerator₂
  rw [Finset.mul_sum]
  refine sum_congr rfl fun ij h => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at h
  have hc : c^n = c^ij.1 * c^ij.2 := by rw [← pow_add, h]
  rw [hc, mul_pow, mul_pow]; ring

lemma neg' (n : ℕ) (p q x y : ℂ) : N n p q (-x) (-y) = (-1) ^ n * N n p q x y := by
  have := smul' n p q (-1) x y
  simpa using this

lemma swap' (n : ℕ) (p q x y : ℂ) : N n p q x y = N n q p y x := by
  unfold carlsonRPolynomialNumerator₂
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun ij h => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at h
  have : n.choose ij.1 = n.choose ij.2 := by
    rw [← h]; exact Nat.choose_symm_add
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [this]; ring

lemma odd' (n : ℕ) (hn : Odd n) (b x : ℂ) : N n b b x (-x) = 0 := by
  have h1 := swap' n b b x (-x)
  have h2 := neg' n b b x (-x)
  rw [neg_neg, ← h1, hn.neg_one_pow] at h2
  linear_combination (1/2 : ℂ) * h2

lemma ch (n i : ℕ) : (((n+1).choose (i+1) : ℕ) : ℂ) * ((i:ℂ)+1) = ((n:ℂ)+1) * (n.choose i : ℂ) := by
  have := Nat.add_one_mul_choose_eq n i
  exact_mod_cast this.symm

lemma D1 (n : ℕ) (p q x y : ℂ) :
    ∑ ij ∈ antidiagonal (n+1), ((n+1).choose ij.1 : ℂ) * (ascPochhammer ℂ ij.1).eval p * (ascPochhammer ℂ ij.2).eval q
      * ((ij.1 : ℂ) * x ^ (ij.1 - 1)) * y ^ ij.2 = ((n:ℂ)+1) * p * N n (p+1) q x y := by
  unfold carlsonRPolynomialNumerator₂
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [pocL p, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination (p * (ascPochhammer ℂ ij.1).eval (p+1) * (ascPochhammer ℂ ij.2).eval q * x ^ ij.1 * y ^ ij.2) * ch n ij.1

lemma D2 (n : ℕ) (p q x y : ℂ) :
    ∑ ij ∈ antidiagonal (n+1), ((n+1).choose ij.1 : ℂ) * (ascPochhammer ℂ ij.1).eval p * (ascPochhammer ℂ ij.2).eval q
      * x ^ ij.1 * ((ij.2 : ℂ) * y ^ (ij.2 - 1)) = ((n:ℂ)+1) * q * N n p (q+1) x y := by
  rw [swap' n p (q+1) x y, ← D1 n q p y x]
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun ij h => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at h
  have : (n+1).choose ij.1 = (n+1).choose ij.2 := by
    rw [← h]; exact Nat.choose_symm_add
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [this]; ring

lemma derL (n : ℕ) (p q x y : ℂ) : HasDerivAt (fun w => N (n+1) p q w y) (((n:ℂ)+1) * p * N n (p+1) q x y) x := by
  rw [← D1]
  unfold carlsonRPolynomialNumerator₂
  refine HasDerivAt.fun_sum fun ij _ => ?_
  exact ((hasDerivAt_pow ij.1 x).const_mul _).mul_const _

lemma derR (n : ℕ) (p q x y : ℂ) : HasDerivAt (fun w => N (n+1) p q x w) (((n:ℂ)+1) * q * N n p (q+1) x y) y := by
  rw [← D2]
  unfold carlsonRPolynomialNumerator₂
  refine HasDerivAt.fun_sum fun ij _ => ?_
  exact (hasDerivAt_pow ij.2 y).const_mul _

lemma shift' (n : ℕ) (p q x y : ℂ) : p * N n (p+1) q x y + q * N n p (q+1) x y = (p+q+n) * N n p q x y := by
  unfold carlsonRPolynomialNumerator₂
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ij h => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at h
  have hn : (n:ℂ) = ij.1 + ij.2 := by rw [← h]; push_cast; ring
  rw [hn]
  linear_combination ((n.choose ij.1 : ℂ) * (ascPochhammer ℂ ij.2).eval q * x ^ ij.1 * y ^ ij.2) * pocR p ij.1
    + ((n.choose ij.1 : ℂ) * (ascPochhammer ℂ ij.1).eval p * x ^ ij.1 * y ^ ij.2) * pocR q ij.2

lemma trans' (n : ℕ) (p q x y w : ℂ) : HasDerivAt (fun t => N (n+1) p q (x+t) (y+t))
    (((n:ℂ)+1) * (p+q+n) * N n p q (x+w) (y+w)) w := by
  have e : ((n:ℂ)+1) * (p+q+n) * N n p q (x+w) (y+w)
      = ((n:ℂ)+1) * p * N n (p+1) q (x+w) (y+w) + ((n:ℂ)+1) * q * N n p (q+1) (x+w) (y+w) := by
    linear_combination (-((n:ℂ)+1)) * shift' n p q (x+w) (y+w)
  rw [e, ← D1, ← D2, ← sum_add_distrib]
  unfold carlsonRPolynomialNumerator₂
  refine HasDerivAt.fun_sum fun ij _ => ?_
  have hx : HasDerivAt (fun t => (x+t)^ij.1) ((ij.1:ℂ) * (x+w)^(ij.1-1)) w := by
    simpa using ((hasDerivAt_id w).const_add x).fun_pow ij.1
  have hy : HasDerivAt (fun t => (y+t)^ij.2) ((ij.2:ℂ) * (y+w)^(ij.2-1)) w := by
    simpa using ((hasDerivAt_id w).const_add y).fun_pow ij.2
  exact (hx.const_mul _).mul hy

lemma rec' (n : ℕ) (b w : ℂ) : N (n+2) b b w (-w) = ((n:ℂ)+1) * (n + 2*b) * w^2 * N n b b w (-w) := by
  -- power series argument
  let A : ℂ → ℂ → PowerSeries ℂ := fun c z => PowerSeries.mk fun i => (ascPochhammer ℂ i).eval c / (i.factorial : ℂ) * z^i
  have hA : ∀ c z : ℂ, (PowerSeries.derivative ℂ) (A c z) * (1 - PowerSeries.C z * PowerSeries.X)
      = PowerSeries.C (c * z) * A c z := by
    intro c z
    have key : (PowerSeries.derivative ℂ) (A c z) = PowerSeries.C (c*z) * A c z + PowerSeries.C z * (PowerSeries.X * (PowerSeries.derivative ℂ) (A c z)) := by
      ext m
      rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
      cases m with
      | zero =>
        simp [A, ascPochhammer_one]
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        simp only [A, PowerSeries.coeff_mk]
        have h1 : ((k+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have h2 : ((k+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : k+2 ≠ 0)
        rw [show (k+1+1) = k+2 from rfl, ascPochhammer_succ_eval (k+1), Nat.factorial_succ (k+1)]
        generalize eval c (ascPochhammer ℂ (k+1)) = Q
        generalize hF : (((k+1).factorial : ℕ) : ℂ) = Fk at h1 ⊢
        push_cast [hF] at h2 ⊢
        rw [pow_succ z (k+1)]
        have h4 : (k:ℂ)+1+1 = k+2 := by ring
        rw [h4]
        field_simp
    linear_combination key
  have hcoef : ∀ m : ℕ, PowerSeries.coeff m (A b w * A b (-w)) = N m b b w (-w) / (m.factorial : ℂ) := by
    intro m
    rw [PowerSeries.coeff_mul]
    unfold carlsonRPolynomialNumerator₂
    rw [sum_div]
    refine sum_congr rfl fun ij h => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at h
    simp only [A, PowerSeries.coeff_mk]
    have e : (m.choose ij.1 : ℂ) = (m.factorial : ℂ) / ((ij.1.factorial : ℂ) * (ij.2.factorial : ℂ)) := by
      rw [← h, Nat.cast_add_choose]
    rw [e]
    have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (ij.1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h3 : (ij.2.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  set F := A b w * A b (-w) with hF
  have ode : (PowerSeries.derivative ℂ) F = PowerSeries.C (w^2) * (PowerSeries.X * (PowerSeries.X * (PowerSeries.derivative ℂ) F))
      + PowerSeries.C (2 * b * w^2) * (PowerSeries.X * F) := by
    have h1 := hA b w
    have h2 := hA b (-w)
    have hd : (PowerSeries.derivative ℂ) F = A b w * (PowerSeries.derivative ℂ) (A b (-w)) + A b (-w) * (PowerSeries.derivative ℂ) (A b w) := by
      rw [hF, Derivation.leibniz]; rfl
    rw [hd]
    simp only [map_mul, map_neg, map_pow, map_ofNat] at h1 h2 ⊢
    linear_combination (A b (-w) * (1 + PowerSeries.C w * PowerSeries.X)) * h1
      + (A b w * (1 - PowerSeries.C w * PowerSeries.X)) * h2
  have hc := congrArg (PowerSeries.coeff (n+1)) ode
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hc
  have hX : PowerSeries.coeff n (PowerSeries.X * (PowerSeries.derivative ℂ) F) = (n:ℂ) * PowerSeries.coeff n F := by
    cases n with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
  rw [hX, hcoef, hcoef] at hc
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h3 : ((n:ℂ)+1+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  rw [show n+1+1 = n+2 from rfl, Nat.factorial_succ (n+1), Nat.factorial_succ n] at hc
  push_cast at hc
  field_simp at hc
  linear_combination hc

lemma even' (n : ℕ) (b w : ℂ) : N (2*n) b b w (-w) = 4^n * (ascPochhammer ℂ n).eval b * (ascPochhammer ℂ n).eval (1/2) * w^(2*n) := by
  induction n with
  | zero => simp [carlsonRPolynomialNumerator₂]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 from by ring, rec', ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ, pow_add]
    push_cast; ring

end P2MCarl

end P2MCarlPrelude


set_option autoImplicit true
section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
theorem _root_.solution (n : ℕ) (β w : ℂ) :
    carlsonRPolynomialNumerator₂ (2 * n) β β w (-w) =
      4 ^ n * (ascPochhammer ℂ n).eval β *
        (ascPochhammer ℂ n).eval (1 / 2) * w ^ (2 * n)  := by
  exact P2MCarl.even' n β w



