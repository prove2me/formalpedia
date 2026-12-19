-- Prove2me | solution 1 for CovariantLearning.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:40:41.902034+00:00
-- url     : https://prove2.me/submissions/1e060a79-5c02-4807-9c37-a5e8fa9f6839

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

open CovariantLearning
open MeasureTheory Polynomial

noncomputable section

namespace L21

/-- Gaussian weight `w(u) = exp(-u²/2)`. -/
def w (u : ℝ) : ℝ := Real.exp (-u ^ 2 / 2)

lemma derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = ((n + 1 : ℕ) : ℤ[X]) * hermite n := by
  induction n with
  | zero => simp [hermite_one, hermite_zero]
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_natCast, zero_mul, zero_add, hermite_succ n]
    push_cast
    ring

lemma integrable_pow_w (k : ℕ) : Integrable (fun u : ℝ => u ^ k * w u) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [w, Real.rpow_natCast]
  congr 2; ring

lemma integrable_poly_w (Q : ℝ[X]) : Integrable (fun u : ℝ => Q.eval u * w u) := by
  induction Q using Polynomial.induction_on' with
  | add P R hP hR =>
    refine (hP.add hR).congr (Filter.Eventually.of_forall fun y => ?_)
    simp [add_mul]
  | monomial k c => simpa [mul_assoc] using (integrable_pow_w k).const_mul c

lemma aeval_eq_eval (q : ℤ[X]) (u : ℝ) : aeval u q = (q.map (Int.castRingHom ℝ)).eval u := by
  simp [aeval_def, eval₂_eq_eval_map]

lemma integrable_aeval_mul_w (q₁ q₂ : ℤ[X]) :
    Integrable (fun u : ℝ => aeval u q₁ * aeval u q₂ * w u) := by
  refine (integrable_poly_w ((q₁ * q₂).map (Int.castRingHom ℝ))).congr
    (Filter.Eventually.of_forall fun u => ?_)
  simp [aeval_eq_eval, Polynomial.map_mul]

lemma hasDerivAt_w (u : ℝ) : HasDerivAt w (-u * w u) u := by
  unfold w
  have h := ((hasDerivAt_pow 2 u).neg.div_const 2).exp
  convert h using 1
  · ext v; simp [neg_div]
  · simp; ring

lemma hasDerivAt_aeval (q : ℤ[X]) (u : ℝ) :
    HasDerivAt (fun u : ℝ => aeval u q) (aeval u (derivative q)) u :=
  Polynomial.hasDerivAt_aeval q u

/-- `J(m,n) = ∫ He_m He_n w`. -/
def J (m n : ℕ) : ℝ := ∫ u : ℝ, aeval u (hermite m) * aeval u (hermite n) * w u

lemma J_comm (m n : ℕ) : J m n = J n m := by
  unfold J; congr 1; funext u; ring

lemma J_succ (m n : ℕ) :
    J m (n + 1) = ∫ u : ℝ, aeval u (derivative (hermite m)) * aeval u (hermite n) * w u := by
  -- v = He_n w, v' = -He_{n+1} w
  have hv : ∀ u : ℝ, HasDerivAt (fun u => aeval u (hermite n) * w u)
      (-(aeval u (hermite (n + 1)) * w u)) u := by
    intro u
    have := (hasDerivAt_aeval (hermite n) u).mul (hasDerivAt_w u)
    refine this.congr_deriv ?_
    rw [hermite_succ]
    simp only [map_sub, map_mul, aeval_X]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun u : ℝ => aeval u (hermite m))
    (v := fun u : ℝ => aeval u (hermite n) * w u)
    (u' := fun u : ℝ => aeval u (derivative (hermite m)))
    (v' := fun u : ℝ => -(aeval u (hermite (n + 1)) * w u))
    (fun u _ => hasDerivAt_aeval _ u) (fun u _ => hv u)
    (by
      have := (integrable_aeval_mul_w (hermite m) (hermite (n + 1))).neg
      refine this.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.mul_apply, Pi.neg_apply]; ring)
    (by
      have := integrable_aeval_mul_w (derivative (hermite m)) (hermite n)
      refine this.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      have := integrable_aeval_mul_w (hermite m) (hermite n)
      refine this.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.mul_apply]; ring)
  unfold J
  have e1 : ∀ u : ℝ, aeval u (hermite m) * -(aeval u (hermite (n + 1)) * w u) =
      -(aeval u (hermite m) * aeval u (hermite (n + 1)) * w u) := fun u => by ring
  have e2 : ∀ u : ℝ, aeval u (derivative (hermite m)) * (aeval u (hermite n) * w u) =
      aeval u (derivative (hermite m)) * aeval u (hermite n) * w u := fun u => by ring
  simp_rw [e1, e2, integral_neg] at h
  linarith

lemma J_zero_zero : J 0 0 = Real.sqrt (2 * Real.pi) := by
  unfold J w
  simp only [hermite_zero, map_one, one_mul]
  have := integral_gaussian (1 / 2)
  rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at this
  rw [← this]
  congr 1; funext u; congr 1; ring

lemma J_eq (n : ℕ) : ∀ m : ℕ,
    J m n = if m = n then Real.sqrt (2 * Real.pi) * n.factorial else 0 := by
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => simp [J_zero_zero]
    | succ k =>
      rw [J_comm, J_succ]
      simp [hermite_zero]
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      rw [J_succ]
      simp [hermite_zero]
    | succ k =>
      rw [J_succ, derivative_hermite_succ]
      have : ∀ u : ℝ, aeval u (((k + 1 : ℕ) : ℤ[X]) * hermite k) * aeval u (hermite n) * w u =
          (k + 1 : ℝ) * (aeval u (hermite k) * aeval u (hermite n) * w u) := by
        intro u; simp only [map_mul, map_natCast]; push_cast; ring
      simp_rw [this]
      rw [integral_const_mul]
      have h2 := ih k
      unfold J at h2
      rw [h2]
      by_cases hk : k = n
      · subst hk; simp [Nat.factorial_succ]; ring
      · simp [hk]

/-! ## Hermite functions -/

lemma pi_quarter_sq : Real.pi ^ ((1 : ℝ) / 4) * Real.pi ^ ((1 : ℝ) / 4) = Real.sqrt Real.pi := by
  rw [← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow]; norm_num

/-- normalisation constant `c_n = π^{-1/4}/√n!`. -/
def cn (n : ℕ) : ℝ := (Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (n.factorial))⁻¹

lemma cn_pos (n : ℕ) : 0 < cn n := by
  unfold cn
  have : 0 < Real.sqrt (n.factorial) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  positivity

lemma hermiteFn_eq (n : ℕ) (x : ℝ) :
    hermiteFn n x = cn n * (aeval (Real.sqrt 2 * x) (hermite n) * Real.exp (-x ^ 2 / 2)) := by
  unfold hermiteFn cn
  rw [aeval_eq_eval]
  field_simp

lemma prod_eq (m n : ℕ) (x : ℝ) :
    hermiteFn m x * hermiteFn n x = cn m * cn n *
      (aeval (Real.sqrt 2 * x) (hermite m) * aeval (Real.sqrt 2 * x) (hermite n) *
        w (Real.sqrt 2 * x)) := by
  rw [hermiteFn_eq, hermiteFn_eq]
  have : w (Real.sqrt 2 * x) = Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by
    unfold w; rw [← Real.exp_add, mul_pow, Real.sq_sqrt (by norm_num)]; congr 1; ring
  rw [this]; ring

lemma integrable_prod (m n : ℕ) : Integrable (fun x : ℝ => hermiteFn m x * hermiteFn n x) := by
  have h := (integrable_aeval_mul_w (hermite m) (hermite n)).comp_mul_left'
    (show Real.sqrt 2 ≠ 0 by positivity)
  refine (h.const_mul (cn m * cn n)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  rw [prod_eq]

lemma ortho (m n : ℕ) :
    ∫ x : ℝ, hermiteFn m x * hermiteFn n x = if m = n then 1 else 0 := by
  simp_rw [prod_eq]
  rw [integral_const_mul]
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ => aeval u (hermite m) * aeval u (hermite n) * w u) (Real.sqrt 2)
  rw [h]
  have hJ := J_eq n m
  unfold J at hJ
  rw [hJ]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [abs_of_pos (inv_pos.mpr h2), smul_eq_mul]
  split_ifs with hmn
  · subst hmn
    unfold cn
    have hf : (0 : ℝ) < Real.sqrt (m.factorial) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m)
    have hff : Real.sqrt (m.factorial) * Real.sqrt (m.factorial) = m.factorial :=
      Real.mul_self_sqrt (by positivity)
    have hpi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) _
    rw [hpi]
    have hq := pi_quarter_sq
    have hp : 0 < Real.pi ^ ((1 : ℝ) / 4) := by positivity
    have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    nlinarith [hq, hff]
  · simp

/-- derivative of the Hermite function. -/
def dphi (n : ℕ) (x : ℝ) : ℝ :=
  cn n * ((Real.sqrt 2 * aeval (Real.sqrt 2 * x) (derivative (hermite n)) -
    x * aeval (Real.sqrt 2 * x) (hermite n)) * Real.exp (-x ^ 2 / 2))

lemma hasDerivAt_hermiteFn (n : ℕ) (x : ℝ) : HasDerivAt (hermiteFn n) (dphi n x) x := by
  have e : hermiteFn n = fun x => cn n * (aeval (Real.sqrt 2 * x) (hermite n) * w x) := by
    funext x; rw [hermiteFn_eq]; rfl
  rw [e]
  have h1 : HasDerivAt (fun x : ℝ => aeval (Real.sqrt 2 * x) (hermite n))
      (aeval (Real.sqrt 2 * x) (derivative (hermite n)) * Real.sqrt 2) x := by
    have := (hasDerivAt_aeval (hermite n) (Real.sqrt 2 * x)).comp x
      ((hasDerivAt_id x).const_mul (Real.sqrt 2))
    refine this.congr_deriv ?_
    simp
  have h2 := (h1.mul (hasDerivAt_w x)).const_mul (cn n)
  refine h2.congr_deriv ?_
  unfold dphi w; ring

lemma cn_succ (n : ℕ) : cn n = Real.sqrt (n + 1) * cn (n + 1) := by
  unfold cn
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  have hf : (0 : ℝ) < Real.sqrt (n.factorial) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
  have hn : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hp : 0 < Real.pi ^ ((1 : ℝ) / 4) := by positivity
  push_cast
  field_simp

lemma ladderQ (n : ℕ) (x : ℝ) :
    x * hermiteFn n x - dphi n x = Real.sqrt (2 * (n + 1)) * hermiteFn (n + 1) x := by
  rw [hermiteFn_eq, hermiteFn_eq, hermite_succ]
  unfold dphi
  simp only [map_sub, map_mul, aeval_X]
  rw [cn_succ n, Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(Real.sqrt ((n : ℝ) + 1) * cn (n + 1) * x *
    aeval (Real.sqrt 2 * x) (hermite n) * Real.exp (-x ^ 2 / 2))) * h2

lemma ladderP (n : ℕ) (x : ℝ) :
    x * hermiteFn n x + dphi n x = Real.sqrt (2 * n) * hermiteFn (n - 1) x := by
  cases n with
  | zero =>
    unfold dphi; rw [hermiteFn_eq]; simp [hermite_zero]; ring
  | succ k =>
    rw [hermiteFn_eq, Nat.add_sub_cancel, hermiteFn_eq]
    unfold dphi
    rw [derivative_hermite_succ, cn_succ k]
    simp only [map_mul, map_natCast]
    rw [Real.sqrt_mul (by norm_num)]
    have hk : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    push_cast
    linear_combination (-(Real.sqrt 2 * cn (k + 1) *
      aeval (Real.sqrt 2 * x) (hermite k) * Real.exp (-x ^ 2 / 2))) * hk

/-! ## Gram computations -/

lemma sq_sum_eq {t : ℕ} (ψ : ℕ → ℝ → ℝ) (c : Fin (t + 1) → ℝ) (x : ℝ) :
    (∑ n : Fin (t + 1), c n * ψ n x) ^ 2 =
      ∑ m : Fin (t + 1), ∑ n : Fin (t + 1), c m * c n * (ψ m x * ψ n x) := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  ring

lemma integrable_sq_sum {t : ℕ} (ψ : ℕ → ℝ → ℝ)
    (hint : ∀ m n, Integrable (fun x => ψ m x * ψ n x)) (c : Fin (t + 1) → ℝ) :
    Integrable (fun x => (∑ n : Fin (t + 1), c n * ψ n x) ^ 2) := by
  simp_rw [sq_sum_eq]
  exact integrable_finsetSum _ (fun m _ => integrable_finsetSum _
    (fun n _ => (hint m n).const_mul _))

lemma gram {t : ℕ} (ψ : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (hint : ∀ m n, Integrable (fun x => ψ m x * ψ n x))
    (hg : ∀ m n, ∫ x, ψ m x * ψ n x = if m = n then lam n else 0) (c : Fin (t + 1) → ℝ) :
    ∫ x, (∑ n : Fin (t + 1), c n * ψ n x) ^ 2 = ∑ n : Fin (t + 1), lam n * c n ^ 2 := by
  simp_rw [sq_sum_eq]
  have hs : ∀ m ∈ (Finset.univ : Finset (Fin (t + 1))),
      Integrable (fun x => ∑ n : Fin (t + 1), c m * c n * (ψ m x * ψ n x)) :=
    fun m _ => integrable_finsetSum _ (fun n _ => (hint m n).const_mul _)
  rw [integral_finsetSum _ hs]
  have hin : ∀ m : Fin (t + 1), ∫ x, ∑ n : Fin (t + 1), c m * c n * (ψ m x * ψ n x) =
      ∑ n : Fin (t + 1), c m * c n * (if (m : ℕ) = n then lam n else 0) := by
    intro m
    have hs2 : ∀ n ∈ (Finset.univ : Finset (Fin (t + 1))),
        Integrable (fun x => c m * c n * (ψ m x * ψ n x)) := fun n _ => (hint m n).const_mul _
    rw [integral_finsetSum _ hs2]
    simp_rw [integral_const_mul, hg]
  simp_rw [hin, Fin.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

lemma ortho_Q (m n : ℕ) :
    ∫ x, (Real.sqrt (2 * (m + 1)) * hermiteFn (m + 1) x) *
      (Real.sqrt (2 * (n + 1)) * hermiteFn (n + 1) x) =
      if m = n then 2 * ((n : ℝ) + 1) else 0 := by
  have e : ∀ x, (Real.sqrt (2 * (m + 1)) * hermiteFn (m + 1) x) *
      (Real.sqrt (2 * (n + 1)) * hermiteFn (n + 1) x) =
      (Real.sqrt (2 * (m + 1)) * Real.sqrt (2 * (n + 1))) *
        (hermiteFn (m + 1) x * hermiteFn (n + 1) x) := fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, ortho]
  split_ifs with h1 h2 h2
  · subst h2; rw [Real.mul_self_sqrt (by positivity), mul_one]
  · omega
  · omega
  · ring

lemma ortho_P (m n : ℕ) :
    ∫ x, (Real.sqrt (2 * m) * hermiteFn (m - 1) x) *
      (Real.sqrt (2 * n) * hermiteFn (n - 1) x) = if m = n then 2 * (n : ℝ) else 0 := by
  have e : ∀ x, (Real.sqrt (2 * m) * hermiteFn (m - 1) x) *
      (Real.sqrt (2 * n) * hermiteFn (n - 1) x) =
      (Real.sqrt (2 * m) * Real.sqrt (2 * n)) *
        (hermiteFn (m - 1) x * hermiteFn (n - 1) x) := fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, ortho]
  split_ifs with h1 h2 h2
  · subst h2; rw [Real.mul_self_sqrt (by positivity), mul_one]
  · -- m - 1 = n - 1 but m ≠ n : one of them is zero
    have : m = 0 ∨ n = 0 := by omega
    rcases this with h | h <;> simp [h]
  · omega
  · ring

lemma integrable_Q (m n : ℕ) : Integrable (fun x => (Real.sqrt (2 * (m + 1)) *
    hermiteFn (m + 1) x) * (Real.sqrt (2 * (n + 1)) * hermiteFn (n + 1) x)) := by
  refine ((integrable_prod (m + 1) (n + 1)).const_mul
    (Real.sqrt (2 * (m + 1)) * Real.sqrt (2 * (n + 1)))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring

lemma integrable_P (m n : ℕ) : Integrable (fun x => (Real.sqrt (2 * m) *
    hermiteFn (m - 1) x) * (Real.sqrt (2 * n) * hermiteFn (n - 1) x)) := by
  refine ((integrable_prod (m - 1) (n - 1)).const_mul
    (Real.sqrt (2 * m) * Real.sqrt (2 * n))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring

/-! ## Real combinations `U = Σ b_n φ_n` -/

def U {t : ℕ} (b : Fin (t + 1) → ℝ) (x : ℝ) : ℝ := ∑ n : Fin (t + 1), b n * hermiteFn n x
def dU {t : ℕ} (b : Fin (t + 1) → ℝ) (x : ℝ) : ℝ := ∑ n : Fin (t + 1), b n * dphi n x

lemma hasDerivAt_U {t : ℕ} (b : Fin (t + 1) → ℝ) (x : ℝ) : HasDerivAt (U b) (dU b x) x := by
  unfold U dU
  have := HasDerivAt.sum (u := Finset.univ) (A := fun (n : Fin (t + 1)) (y : ℝ) =>
    b n * hermiteFn n y) (A' := fun n => b n * dphi n x) (x := x)
    (fun n _ => (hasDerivAt_hermiteFn n x).const_mul (b n))
  rw [show (fun x => ∑ n : Fin (t + 1), b n * hermiteFn n x) =
    ∑ i : Fin (t + 1), (fun y => b i * hermiteFn i y) from by
      funext y; simp [Finset.sum_apply]]
  exact this

lemma continuous_hermiteFn (n : ℕ) : Continuous (hermiteFn n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hermiteFn n x).continuousAt

lemma continuous_dphi (n : ℕ) : Continuous (dphi n) := by
  unfold dphi
  have h1 : Continuous fun x : ℝ => aeval (Real.sqrt 2 * x) (derivative (hermite n)) :=
    (Polynomial.continuous_aeval _).comp (continuous_const.mul continuous_id)
  have h2 : Continuous fun x : ℝ => aeval (Real.sqrt 2 * x) (hermite n) :=
    (Polynomial.continuous_aeval _).comp (continuous_const.mul continuous_id)
  fun_prop

lemma continuous_U {t : ℕ} (b : Fin (t + 1) → ℝ) : Continuous (U b) := by
  unfold U
  have := fun n => continuous_hermiteFn n
  fun_prop

lemma continuous_dU {t : ℕ} (b : Fin (t + 1) → ℝ) : Continuous (dU b) := by
  unfold dU
  have := fun n => continuous_dphi n
  fun_prop

lemma E0 {t : ℕ} (b : Fin (t + 1) → ℝ) : ∫ x, U b x ^ 2 = ∑ n, b n ^ 2 := by
  unfold U
  rw [gram hermiteFn (fun _ => 1) integrable_prod ortho b]
  simp

lemma integrable_U2 {t : ℕ} (b : Fin (t + 1) → ℝ) : Integrable (fun x => U b x ^ 2) := by
  unfold U; exact integrable_sq_sum hermiteFn integrable_prod b

lemma plus_eq {t : ℕ} (b : Fin (t + 1) → ℝ) (x : ℝ) :
    x * U b x + dU b x = ∑ n : Fin (t + 1), b n *
      (Real.sqrt (2 * (n : ℕ)) * hermiteFn ((n : ℕ) - 1) x) := by
  unfold U dU
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← ladderP]; ring

lemma minus_eq {t : ℕ} (b : Fin (t + 1) → ℝ) (x : ℝ) :
    x * U b x - dU b x = ∑ n : Fin (t + 1), b n *
      (Real.sqrt (2 * ((n : ℕ) + 1)) * hermiteFn ((n : ℕ) + 1) x) := by
  unfold U dU
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [← ladderQ]; ring

lemma integrable_plus {t : ℕ} (b : Fin (t + 1) → ℝ) :
    Integrable (fun x => (x * U b x + dU b x) ^ 2) := by
  simp_rw [plus_eq]
  exact integrable_sq_sum (fun n x => Real.sqrt (2 * n) * hermiteFn (n - 1) x) integrable_P b

lemma integrable_minus {t : ℕ} (b : Fin (t + 1) → ℝ) :
    Integrable (fun x => (x * U b x - dU b x) ^ 2) := by
  simp_rw [minus_eq]
  exact integrable_sq_sum (fun n x => Real.sqrt (2 * (n + 1)) * hermiteFn (n + 1) x)
    integrable_Q b

lemma DX_eq {t : ℕ} (b : Fin (t + 1) → ℝ) (x : ℝ) :
    dU b x ^ 2 + x ^ 2 * U b x ^ 2 =
      ((x * U b x + dU b x) ^ 2 + (x * U b x - dU b x) ^ 2) / 2 := by ring

lemma integrable_DX {t : ℕ} (b : Fin (t + 1) → ℝ) :
    Integrable (fun x => dU b x ^ 2 + x ^ 2 * U b x ^ 2) := by
  simp_rw [DX_eq]
  exact ((integrable_plus b).add (integrable_minus b)).div_const 2

lemma E1 {t : ℕ} (b : Fin (t + 1) → ℝ) :
    ∫ x, (dU b x ^ 2 + x ^ 2 * U b x ^ 2) = ∑ n : Fin (t + 1), (2 * (n : ℝ) + 1) * b n ^ 2 := by
  simp_rw [DX_eq]
  rw [integral_div, integral_add (integrable_plus b) (integrable_minus b)]
  simp_rw [plus_eq, minus_eq]
  rw [gram (fun n x => Real.sqrt (2 * n) * hermiteFn (n - 1) x) (fun n => 2 * (n : ℝ))
      integrable_P ortho_P b,
    gram (fun n x => Real.sqrt (2 * (n + 1)) * hermiteFn (n + 1) x)
      (fun n => 2 * ((n : ℝ) + 1)) integrable_Q ortho_Q b]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  ring

/-! ## Cell estimate -/

lemma cs_interval (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · have hL : 0 < b - a := by linarith
    set m := (∫ x in a..b, f x) / (b - a) with hm
    have hnn : 0 ≤ ∫ x in a..b, (f x - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have e : ∀ x, (f x - m) ^ 2 = (f x ^ 2 - 2 * m * f x) + m ^ 2 := fun x => by ring
    simp_rw [e] at hnn
    have i1 : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable a b
    have i2 : IntervalIntegrable (fun x => 2 * m * f x) volume a b :=
      (continuous_const.mul hf).intervalIntegrable a b
    rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnn
    have hI : ∫ x in a..b, f x = m * (b - a) := by rw [hm]; field_simp
    rw [hI] at hnn ⊢
    nlinarith [hnn]

lemma diff_sq_le (u du : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (du x) x) (hdu : Continuous du)
    (lo hi c x L : ℝ) (hc : c ∈ Set.Ico lo hi) (hx : x ∈ Set.Ico lo hi) (hlen : |x - c| ≤ L) :
    (u x - u c) ^ 2 ≤ L * ∫ y in Set.Ico lo hi, du y ^ 2 := by
  have hint : IntegrableOn (fun y => du y ^ 2) (Set.Ico lo hi) :=
    ((hdu.pow 2).integrableOn_Icc (a := lo) (b := hi)).mono_set Set.Ico_subset_Icc_self
  have hpos : ∀ y, 0 ≤ du y ^ 2 := fun y => sq_nonneg _
  rcases le_or_gt c x with hcx | hcx
  · have hf : u x - u c = ∫ y in c..x, du y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hu y)
        (hdu.intervalIntegrable c x)).symm
    have h1 := cs_interval du hdu c x hcx
    have h2 : ∫ y in c..x, du y ^ 2 ≤ ∫ y in Set.Ico lo hi, du y ^ 2 := by
      rw [intervalIntegral.integral_of_le hcx]
      refine setIntegral_mono_set hint (Filter.Eventually.of_forall fun y => hpos y) ?_
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      exact ⟨le_trans hc.1 (le_of_lt hy.1), lt_of_le_of_lt hy.2 hx.2⟩
    have h3 : 0 ≤ ∫ y in c..x, du y ^ 2 := intervalIntegral.integral_nonneg hcx (fun y _ => hpos y)
    have h4 : x - c ≤ L := by rw [abs_of_nonneg (by linarith)] at hlen; exact hlen
    have hL : 0 ≤ L := le_trans (abs_nonneg _) hlen
    rw [hf]
    calc (∫ y in c..x, du y) ^ 2 ≤ (x - c) * ∫ y in c..x, du y ^ 2 := h1
      _ ≤ L * ∫ y in c..x, du y ^ 2 := mul_le_mul_of_nonneg_right h4 h3
      _ ≤ L * ∫ y in Set.Ico lo hi, du y ^ 2 := mul_le_mul_of_nonneg_left h2 hL
  · have hf : u c - u x = ∫ y in x..c, du y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hu y)
        (hdu.intervalIntegrable x c)).symm
    have h1 := cs_interval du hdu x c hcx.le
    have h2 : ∫ y in x..c, du y ^ 2 ≤ ∫ y in Set.Ico lo hi, du y ^ 2 := by
      rw [intervalIntegral.integral_of_le hcx.le]
      refine setIntegral_mono_set hint (Filter.Eventually.of_forall fun y => hpos y) ?_
      refine Filter.Eventually.of_forall (fun y hy => ?_)
      exact ⟨le_trans hx.1 (le_of_lt hy.1), lt_of_le_of_lt hy.2 hc.2⟩
    have h3 : 0 ≤ ∫ y in x..c, du y ^ 2 :=
      intervalIntegral.integral_nonneg hcx.le (fun y _ => hpos y)
    have h4 : c - x ≤ L := by rw [abs_of_neg (by linarith)] at hlen; linarith
    have hL : 0 ≤ L := le_trans (abs_nonneg _) hlen
    rw [show (u x - u c) ^ 2 = (u c - u x) ^ 2 by ring, hf]
    calc (∫ y in x..c, du y) ^ 2 ≤ (c - x) * ∫ y in x..c, du y ^ 2 := h1
      _ ≤ L * ∫ y in x..c, du y ^ 2 := mul_le_mul_of_nonneg_right h4 h3
      _ ≤ L * ∫ y in Set.Ico lo hi, du y ^ 2 := mul_le_mul_of_nonneg_left h2 hL

lemma cell_bound (u du : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (du x) x) (hdu : Continuous du)
    (hcu : Continuous u) (c h : ℝ) (hh : 0 < h) :
    ∫ x in Set.Ico (c - h / 2) (c + h / 2), (u x - u c) ^ 2 ≤
      (h ^ 2 / 2) * ∫ x in Set.Ico (c - h / 2) (c + h / 2), du x ^ 2 := by
  set K := ∫ x in Set.Ico (c - h / 2) (c + h / 2), du x ^ 2
  have hcell : c ∈ Set.Ico (c - h / 2) (c + h / 2) := ⟨by linarith, by linarith⟩
  have hb : ∀ x ∈ Set.Ico (c - h / 2) (c + h / 2), (u x - u c) ^ 2 ≤ h / 2 * K := by
    intro x hx
    refine diff_sq_le u du hu hdu _ _ c x (h / 2) hcell hx ?_
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hi1 : IntegrableOn (fun x => (u x - u c) ^ 2) (Set.Ico (c - h / 2) (c + h / 2)) :=
    (((hcu.sub continuous_const).pow 2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hi2 : IntegrableOn (fun _ : ℝ => h / 2 * K) (Set.Ico (c - h / 2) (c + h / 2)) :=
    integrableOn_const (by simp [Real.volume_Ico])
  calc ∫ x in Set.Ico (c - h / 2) (c + h / 2), (u x - u c) ^ 2
      ≤ ∫ x in Set.Ico (c - h / 2) (c + h / 2), h / 2 * K :=
        setIntegral_mono_on hi1 hi2 measurableSet_Ico hb
    _ = (h ^ 2 / 2) * K := by
        rw [setIntegral_const, Measure.real, Real.volume_Ico,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring

/-! ## Grid geometry -/

lemma gridH_pos (M : ℕ) (hM : 2 ≤ M) : 0 < gridH M := by
  unfold gridH
  apply Real.sqrt_pos.mpr
  have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  positivity

lemma cell_unique (M : ℕ) (hM : 2 ≤ M) (j j' : Fin M) (x : ℝ) (hx : x ∈ gridCell M j)
    (hx' : x ∈ gridCell M j') : j = j' := by
  have hh := gridH_pos M hM
  unfold gridCell at hx hx'
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h1', h2'⟩ := hx'
  have a1 : ((gridIdx j : ℝ) - gridIdx j') * gridH M < gridH M := by nlinarith
  have a2 : ((gridIdx j' : ℝ) - gridIdx j) * gridH M < gridH M := by nlinarith
  have b1 : (gridIdx j : ℝ) - gridIdx j' < 1 := by
    by_contra hc; have hc' := not_lt.mp hc; nlinarith
  have b2 : (gridIdx j' : ℝ) - gridIdx j < 1 := by
    by_contra hc; have hc' := not_lt.mp hc; nlinarith
  have c1 : gridIdx j - gridIdx j' < 1 := by exact_mod_cast b1
  have c2 : gridIdx j' - gridIdx j < 1 := by exact_mod_cast b2
  have : gridIdx j = gridIdx j' := by omega
  unfold gridIdx at this
  ext; omega

lemma sample_on_cell {E : Type*} [Zero E] (M : ℕ) (hM : 2 ≤ M) (f : ℝ → E) (j : Fin M)
    (x : ℝ) (hx : x ∈ gridCell M j) :
    gridSampleEmbed M f x = f ((gridIdx j : ℝ) * gridH M) := by
  unfold gridSampleEmbed
  have hex : ∃ j : Fin M, x ∈ gridCell M j := ⟨j, hx⟩
  rw [dif_pos hex]
  have := cell_unique M hM _ _ x hex.choose_spec hx
  rw [this]

lemma sample_off {E : Type*} [Zero E] (M : ℕ) (f : ℝ → E) (x : ℝ)
    (hx : x ∉ ⋃ j : Fin M, gridCell M j) : gridSampleEmbed M f x = 0 := by
  unfold gridSampleEmbed
  rw [dif_neg]
  simpa using hx

lemma off_bound (M : ℕ) (hM : ∃ e : ℕ, 1 ≤ e ∧ M = 2 ^ e) (x : ℝ)
    (hx : x ∉ ⋃ j : Fin M, gridCell M j) : 1 ≤ gridH M ^ 2 * x ^ 2 := by
  obtain ⟨e, he, rfl⟩ := hM
  set M := 2 ^ e with hMdef
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have heven : 2 * (M / 2) = M := by
    rw [hMdef]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ]; omega
  have hh := gridH_pos M hM2
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hhalf : ((M / 2 : ℕ) : ℝ) = (M : ℝ) / 2 := by
    have : ((2 * (M / 2) : ℕ) : ℝ) = (M : ℝ) := by rw [heven]
    push_cast at this; linarith
  have hh2 : gridH M ^ 2 = 2 * Real.pi / M := by
    unfold gridH; rw [Real.sq_sqrt (by positivity)]
  -- |x| ≥ (M - 1) h / 2
  have habs : (M - 1 : ℝ) * gridH M / 2 ≤ |x| := by
    by_contra hlt0
    have hlt := not_le.mp hlt0
    apply hx
    rw [abs_lt] at hlt
    obtain ⟨hl, hr⟩ := hlt
    set k : ℤ := ⌊x / gridH M + 1 / 2⌋ with hk
    have hk1 : (k : ℝ) ≤ x / gridH M + 1 / 2 := Int.floor_le _
    have hk2 : x / gridH M + 1 / 2 < k + 1 := Int.lt_floor_add_one _
    have hxl : -((M - 1 : ℝ) / 2) < x / gridH M := by
      rw [lt_div_iff₀ hh]; nlinarith
    have hxr : x / gridH M < (M - 1 : ℝ) / 2 := by
      rw [div_lt_iff₀ hh]; nlinarith
    have hklo : -((M : ℝ) / 2) < k := by linarith
    have hkhi : (k : ℝ) < (M : ℝ) / 2 := by linarith
    have hklo' : -((M / 2 : ℕ) : ℤ) < k := by
      have : (-((M / 2 : ℕ) : ℤ) : ℝ) < k := by
        rw [Int.cast_natCast, hhalf]; linarith
      exact_mod_cast this
    have hkhi' : k < ((M / 2 : ℕ) : ℤ) := by
      have : (k : ℝ) < (((M / 2 : ℕ) : ℤ) : ℝ) := by
        rw [Int.cast_natCast, hhalf]; linarith
      exact_mod_cast this
    have hnn : 0 ≤ k + ((M / 2 : ℕ) : ℤ) := by omega
    have hlt : (k + ((M / 2 : ℕ) : ℤ)).toNat < M := by omega
    refine Set.mem_iUnion.mpr ⟨⟨(k + ((M / 2 : ℕ) : ℤ)).toNat, hlt⟩, ?_⟩
    have hidx : gridIdx (⟨(k + ((M / 2 : ℕ) : ℤ)).toNat, hlt⟩ : Fin M) = k := by
      unfold gridIdx; simp only; omega
    unfold gridCell
    rw [hidx]
    constructor
    · have := mul_le_mul_of_nonneg_right hk1 hh.le
      rw [add_mul, div_mul_cancel₀ _ hh.ne'] at this
      linarith
    · have := mul_lt_mul_of_pos_right hk2 hh
      rw [add_mul, div_mul_cancel₀ _ hh.ne'] at this
      linarith
  have hR : 1 ≤ (M - 1 : ℝ) * gridH M ^ 2 / 2 := by
    rw [hh2]
    have hpi := Real.pi_gt_three
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hMpos : (0 : ℝ) < M := by linarith
    rw [show (M - 1 : ℝ) * (2 * Real.pi / M) = 2 * Real.pi * (M - 1) / M by ring,
      le_div_iff₀ hMpos]
    nlinarith
  have hx2 : ((M - 1 : ℝ) * gridH M / 2) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    have : 0 ≤ (M - 1 : ℝ) * gridH M / 2 := by
      have : (0 : ℝ) ≤ M - 1 := by linarith
      positivity
    exact pow_le_pow_left₀ this habs 2
  have hR2 : 1 ≤ ((M - 1 : ℝ) * gridH M ^ 2 / 2) ^ 2 := by nlinarith
  calc (1 : ℝ) ≤ ((M - 1 : ℝ) * gridH M ^ 2 / 2) ^ 2 := hR2
    _ = gridH M ^ 2 * ((M - 1 : ℝ) * gridH M / 2) ^ 2 := by ring
    _ ≤ gridH M ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)

/-! ## Components -/

/-- real components of a vector in `ℂ^r`. -/
def comp {r : ℕ} (i : Fin r × Bool) (v : Fin r → ℂ) : ℝ :=
  if i.2 then (v i.1).re else (v i.1).im

lemma normSq_sum_eq {r : ℕ} (v : Fin r → ℂ) :
    ∑ k, Complex.normSq (v k) = ∑ i : Fin r × Bool, comp i v ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [comp, Complex.normSq_apply, sq]

lemma comp_sub {r : ℕ} (i : Fin r × Bool) (v w : Fin r → ℂ) :
    comp i (v - w) = comp i v - comp i w := by
  unfold comp; split_ifs <;> simp

lemma comp_zero {r : ℕ} (i : Fin r × Bool) : comp i (0 : Fin r → ℂ) = 0 := by
  unfold comp; split_ifs <;> simp

/-- coefficient vectors of the components. -/
def bb {t r : ℕ} (cs : Fin (t + 1) → (Fin r → ℂ)) (i : Fin r × Bool) : Fin (t + 1) → ℝ :=
  fun n => comp i (cs n)

lemma comp_f {t r : ℕ} (cs : Fin (t + 1) → (Fin r → ℂ)) (i : Fin r × Bool) (x : ℝ) :
    comp i (∑ n : Fin (t + 1), ((hermiteFn n x : ℝ) : ℂ) • cs n) = U (bb cs i) x := by
  unfold U bb comp
  split_ifs <;> simp [Finset.sum_apply, Complex.re_sum, Complex.im_sum, mul_comm]

/-! ## Assembly -/

theorem main (t M : ℕ) (hM : ∃ e : ℕ, 1 ≤ e ∧ M = 2 ^ e) (r : ℕ)
    (cs : Fin (t + 1) → (Fin r → ℂ)) :
    let f : ℝ → (Fin r → ℂ) := fun x => ∑ n : Fin (t + 1), ((hermiteFn n x : ℝ) : ℂ) • cs n
    ∫⁻ x : ℝ, ENNReal.ofReal (∑ k, Complex.normSq (gridSampleEmbed M f x k - f x k)) ≤
      ENNReal.ofReal (gridH M ^ 2 * (2 * t + 1)) *
        ∫⁻ x : ℝ, ENNReal.ofReal (∑ k, Complex.normSq (f x k)) := by
  intro f
  have hM2 : 2 ≤ M := by
    obtain ⟨e, he, rfl⟩ := hM
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hh : 0 < gridH M := gridH_pos M hM2
  set h := gridH M with hhdef
  set b := bb cs with hbdef
  have hfx : ∀ x i, comp i (f x) = U (b i) x := fun x i => comp_f cs i x
  set S : ℝ → ℝ := fun x => ∑ i : Fin r × Bool, U (b i) x ^ 2 with hSdef
  set D : ℝ → ℝ := fun x => ∑ i : Fin r × Bool, dU (b i) x ^ 2 with hDdef
  set X : ℝ → ℝ := fun x => ∑ i : Fin r × Bool, x ^ 2 * U (b i) x ^ 2 with hXdef
  have hS : ∀ x, ∑ k, Complex.normSq (f x k) = S x := by
    intro x; rw [normSq_sum_eq]; simp only [hSdef, hfx]
  have hSint : Integrable S :=
    integrable_finsetSum _ (fun i _ => integrable_U2 (b i))
  have hSval : ∫ x, S x = ∑ i : Fin r × Bool, ∑ n, b i n ^ 2 := by
    rw [hSdef, integral_finsetSum _ (fun i _ => integrable_U2 (b i))]
    simp_rw [E0]
  have hDX : ∀ x, D x + X x = ∑ i : Fin r × Bool, (dU (b i) x ^ 2 + x ^ 2 * U (b i) x ^ 2) := by
    intro x; simp only [hDdef, hXdef]; rw [← Finset.sum_add_distrib]
  have hYint : Integrable (fun x => D x + X x) := by
    simp_rw [hDX]
    exact integrable_finsetSum _ (fun i _ => integrable_DX (b i))
  have hYval : ∫ x, (D x + X x) =
      ∑ i : Fin r × Bool, ∑ n : Fin (t + 1), (2 * (n : ℝ) + 1) * b i n ^ 2 := by
    simp_rw [hDX]
    rw [integral_finsetSum _ (fun i _ => integrable_DX (b i))]
    simp_rw [E1]
  have hDcont : Continuous D := by
    simp only [hDdef]
    have := fun i => continuous_dU (b i)
    fun_prop
  have hXcont : Continuous X := by
    simp only [hXdef]
    have := fun i => continuous_U (b i)
    fun_prop
  have hDnn : ∀ x, 0 ≤ D x := fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hXnn : ∀ x, 0 ≤ X x := fun x => Finset.sum_nonneg (fun i _ => by positivity)
  -- decomposition
  set A := ⋃ j : Fin M, gridCell M j with hAdef
  have hAmeas : MeasurableSet A := MeasurableSet.iUnion (fun j => measurableSet_Ico)
  set G : ℝ → ENNReal := fun x =>
    ENNReal.ofReal (∑ k, Complex.normSq (gridSampleEmbed M f x k - f x k)) with hGdef
  rw [← lintegral_add_compl G hAmeas]
  -- cells
  have hcell : ∀ j : Fin M, ∫⁻ x in gridCell M j, G x ≤
      ENNReal.ofReal (h ^ 2 / 2) * ∫⁻ x in gridCell M j, ENNReal.ofReal (D x) := by
    intro j
    set c : ℝ := (gridIdx j : ℝ) * h with hc
    have hcellset : gridCell M j = Set.Ico (c - h / 2) (c + h / 2) := rfl
    have hG : ∀ x ∈ gridCell M j, G x =
        ENNReal.ofReal (∑ i : Fin r × Bool, (U (b i) x - U (b i) c) ^ 2) := by
      intro x hx
      simp only [hGdef]
      rw [sample_on_cell M hM2 f j x hx]
      congr 1
      have := normSq_sum_eq (f c - f x)
      simp only [Pi.sub_apply] at this
      rw [this]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [comp_sub, hfx, hfx]; ring
    have hint1 : IntegrableOn (fun x => ∑ i : Fin r × Bool, (U (b i) x - U (b i) c) ^ 2)
        (gridCell M j) := by
      rw [hcellset]
      have : Continuous (fun x => ∑ i : Fin r × Bool, (U (b i) x - U (b i) c) ^ 2) := by
        have := fun i => continuous_U (b i)
        fun_prop
      exact (this.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have hint2 : IntegrableOn D (gridCell M j) := by
      rw [hcellset]
      exact (hDcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have hbound : ∫ x in gridCell M j, ∑ i : Fin r × Bool, (U (b i) x - U (b i) c) ^ 2 ≤
        h ^ 2 / 2 * ∫ x in gridCell M j, D x := by
      rw [integral_finsetSum _ (fun i _ => by
        rw [hcellset]
        have : Continuous (fun x => (U (b i) x - U (b i) c) ^ 2) := by
          have := continuous_U (b i)
          fun_prop
        exact (this.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self)]
      simp only [hDdef]
      rw [integral_finsetSum _ (fun i _ => by
        rw [hcellset]
        exact ((continuous_dU (b i)).pow 2).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self),
        Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hcellset]
      exact cell_bound (U (b i)) (dU (b i)) (hasDerivAt_U (b i)) (continuous_dU (b i))
        (continuous_U (b i)) c h hh
    calc ∫⁻ x in gridCell M j, G x
        = ∫⁻ x in gridCell M j, ENNReal.ofReal
            (∑ i : Fin r × Bool, (U (b i) x - U (b i) c) ^ 2) :=
          setLIntegral_congr_fun measurableSet_Ico hG
      _ = ENNReal.ofReal (∫ x in gridCell M j,
            ∑ i : Fin r × Bool, (U (b i) x - U (b i) c) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint1
            (ae_of_all _ fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal (h ^ 2 / 2 * ∫ x in gridCell M j, D x) :=
          ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (h ^ 2 / 2) * ENNReal.ofReal (∫ x in gridCell M j, D x) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (h ^ 2 / 2) * ∫⁻ x in gridCell M j, ENNReal.ofReal (D x) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun x => hDnn x)]
  have hdisj : Pairwise (Function.onFun Disjoint (gridCell M)) := by
    intro j j' hne
    exact Set.disjoint_left.mpr (fun x hx hx' => hne (cell_unique M hM2 j j' x hx hx'))
  have hA : ∫⁻ x in A, G x ≤ ENNReal.ofReal (h ^ 2 / 2) * ∫⁻ x, ENNReal.ofReal (D x) := by
    rw [hAdef, lintegral_iUnion (s := gridCell M) (fun j => measurableSet_Ico) hdisj,
      tsum_fintype]
    calc ∑ j : Fin M, ∫⁻ x in gridCell M j, G x
        ≤ ∑ j : Fin M, ENNReal.ofReal (h ^ 2 / 2) *
            ∫⁻ x in gridCell M j, ENNReal.ofReal (D x) := Finset.sum_le_sum (fun j _ => hcell j)
      _ = ENNReal.ofReal (h ^ 2 / 2) * ∫⁻ x in ⋃ j : Fin M, gridCell M j, ENNReal.ofReal (D x) := by
          rw [← Finset.mul_sum, lintegral_iUnion (s := gridCell M) (fun j => measurableSet_Ico)
            hdisj, tsum_fintype]
      _ ≤ ENNReal.ofReal (h ^ 2 / 2) * ∫⁻ x, ENNReal.ofReal (D x) := by
          gcongr
          exact Measure.restrict_le_self
  -- outside
  have hout : ∫⁻ x in Aᶜ, G x ≤ ENNReal.ofReal (h ^ 2) * ∫⁻ x, ENNReal.ofReal (X x) := by
    have hpt : ∀ x ∈ Aᶜ, G x ≤ ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (X x) := by
      intro x hx
      simp only [hGdef]
      rw [sample_off M f x hx]
      have h1 := off_bound M hM x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e : ∑ k, Complex.normSq ((0 : Fin r → ℂ) k - f x k) = S x := by
        rw [← hS x]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp
      rw [e]
      simp only [hSdef, hXdef]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have : 0 ≤ U (b i) x ^ 2 := sq_nonneg _
      nlinarith
    calc ∫⁻ x in Aᶜ, G x ≤ ∫⁻ x in Aᶜ, ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (X x) :=
          setLIntegral_mono' hAmeas.compl hpt
      _ ≤ ∫⁻ x, ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (X x) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (h ^ 2) * ∫⁻ x, ENNReal.ofReal (X x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- combine
  have hDmeas : Measurable fun x => ENNReal.ofReal (D x) :=
    ENNReal.measurable_ofReal.comp hDcont.measurable
  have hsumDX : (∫⁻ x, ENNReal.ofReal (D x)) + (∫⁻ x, ENNReal.ofReal (X x)) =
      ENNReal.ofReal (∑ i : Fin r × Bool, ∑ n : Fin (t + 1), (2 * (n : ℝ) + 1) * b i n ^ 2) := by
    calc (∫⁻ x, ENNReal.ofReal (D x)) + (∫⁻ x, ENNReal.ofReal (X x))
        = ∫⁻ x, (ENNReal.ofReal (D x) + ENNReal.ofReal (X x)) :=
          (lintegral_add_left hDmeas _).symm
      _ = ∫⁻ x, ENNReal.ofReal (D x + X x) := by
          congr 1; funext x; rw [ENNReal.ofReal_add (hDnn x) (hXnn x)]
      _ = ENNReal.ofReal (∫ x, (D x + X x)) :=
          (ofReal_integral_eq_lintegral_ofReal hYint
            (ae_of_all _ fun x => add_nonneg (hDnn x) (hXnn x))).symm
      _ = _ := by rw [hYval]
  have hRHS : ∫⁻ x, ENNReal.ofReal (∑ k, Complex.normSq (f x k)) =
      ENNReal.ofReal (∑ i : Fin r × Bool, ∑ n, b i n ^ 2) := by
    simp_rw [hS]
    rw [← hSval, ofReal_integral_eq_lintegral_ofReal hSint
      (ae_of_all _ fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  have hcoef : ∑ i : Fin r × Bool, ∑ n : Fin (t + 1), (2 * (n : ℝ) + 1) * b i n ^ 2 ≤
      (2 * t + 1) * ∑ i : Fin r × Bool, ∑ n, b i n ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hn : (n : ℝ) ≤ t := by exact_mod_cast Nat.lt_succ_iff.mp n.isLt
    have : 0 ≤ b i n ^ 2 := sq_nonneg _
    nlinarith
  have hQnn : 0 ≤ ∑ i : Fin r × Bool, ∑ n : Fin (t + 1), b i n ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun n _ => sq_nonneg _))
  rw [hRHS]
  calc (∫⁻ x in A, G x) + (∫⁻ x in Aᶜ, G x)
      ≤ ENNReal.ofReal (h ^ 2 / 2) * (∫⁻ x, ENNReal.ofReal (D x)) +
          ENNReal.ofReal (h ^ 2) * (∫⁻ x, ENNReal.ofReal (X x)) := add_le_add hA hout
    _ ≤ ENNReal.ofReal (h ^ 2) * (∫⁻ x, ENNReal.ofReal (D x)) +
          ENNReal.ofReal (h ^ 2) * (∫⁻ x, ENNReal.ofReal (X x)) := by
        gcongr
        nlinarith [sq_nonneg h]
    _ = ENNReal.ofReal (h ^ 2) *
          ENNReal.ofReal (∑ i : Fin r × Bool, ∑ n : Fin (t + 1), (2 * (n : ℝ) + 1) * b i n ^ 2) := by
        rw [← mul_add, hsumDX]
    _ ≤ ENNReal.ofReal (h ^ 2) *
          ENNReal.ofReal ((2 * t + 1) * ∑ i : Fin r × Bool, ∑ n, b i n ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (h ^ 2 * (2 * t + 1)) *
          ENNReal.ofReal (∑ i : Fin r × Bool, ∑ n, b i n ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end L21

/-- **Lemma 21** (grid comparison), arXiv:2609.39280v1, p. 48. -/
theorem solution (t M : ℕ) (hM : ∃ e : ℕ, 1 ≤ e ∧ M = 2 ^ e) (r : ℕ)
    (cs : Fin (t + 1) → (Fin r → ℂ)) :
    let f : ℝ → (Fin r → ℂ) := fun x => ∑ n : Fin (t + 1), ((hermiteFn n x : ℝ) : ℂ) • cs n
    ∫⁻ x : ℝ, ENNReal.ofReal (∑ k, Complex.normSq (gridSampleEmbed M f x k - f x k)) ≤
      ENNReal.ofReal (gridH M ^ 2 * (2 * t + 1)) *
        ∫⁻ x : ℝ, ENNReal.ofReal (∑ k, Complex.normSq (f x k)) :=
  L21.main t M hM r cs
