-- Prove2me | solution 1 for BraneBrauer.Orthogonal.orthogonality_7_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:31:16.390094+00:00
-- url     : https://prove2.me/submissions/14c9129e-4494-4a7f-8160-31805c2cc9d4

import Mathlib
import Definitions.hex_49.hex_a3.Def_BraneBrauer_Orthogonal_Setting

noncomputable section

open BraneBrauer.Orthogonal

namespace P2M_4b923a35
open Matrix MeasureTheory ProbabilityTheory

lemma moment_rec (v : NNReal) (n : ℕ) :
    ∫ x, x ^ (n + 2) ∂(gaussianReal 0 v) =
      (n + 1) * (v : ℝ) * ∫ x, x ^ n ∂(gaussianReal 0 v) := by
  set f : ℕ → ℝ → ℝ := fun n t => ∫ x, x ^ n * Real.exp (t * x) ∂(gaussianReal 0 v) with hf
  have hd : ∀ n t, HasDerivAt (f n) (f (n+1) t) t := by
    intro n t
    have := hasDerivAt_integral_pow_mul_exp_real (X := id) (μ := gaussianReal 0 v) (t := t)
      (by simp) n
    simpa using this
  have h0 : ∀ t, f 0 t = Real.exp (v * t ^ 2 / 2) := by
    intro t
    have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
    simp only [mgf, id, zero_mul, zero_add] at h2
    simp only [hf, pow_zero, one_mul]
    exact h2
  have h1 : ∀ t, f 1 t = v * t * f 0 t := by
    intro t
    have e : f 0 = fun t => Real.exp (v * t ^ 2 / 2) := funext h0
    have hd0 : HasDerivAt (f 0) (Real.exp (v * t ^ 2 / 2) * (v * (2 * t) / 2)) t := by
      rw [e]
      have := (((hasDerivAt_pow 2 t).const_mul (v:ℝ)).div_const 2).exp
      convert this using 1
      simp
    rw [(hd 0 t).unique hd0, h0]; ring
  have hrec : ∀ n t, f (n+2) t = v * t * f (n+1) t + (n+1) * v * f n t := by
    intro n
    induction n with
    | zero =>
      intro t
      have e : f 1 = fun t => v * t * f 0 t := funext h1
      have key : HasDerivAt (fun s => (v:ℝ) * s * f 0 s) ((v:ℝ) * 1 * f 0 t + (v:ℝ) * t * f 1 t) t :=
        ((hasDerivAt_id' t).const_mul (v:ℝ)).mul (hd 0 t)
      have hd1 := key
      rw [← e] at hd1
      rw [(hd 1 t).unique hd1]; push_cast; ring
    | succ n ih =>
      intro t
      have e : f (n+2) = fun t => v * t * f (n+1) t + (n+1) * v * f n t := funext ih
      have key : HasDerivAt (fun s => (v:ℝ) * s * f (n+1) s + (n+1) * (v:ℝ) * f n s)
          ((v:ℝ) * 1 * f (n+1) t + (v:ℝ) * t * f (n+2) t + (n+1) * (v:ℝ) * f (n+1) t) t :=
        (((hasDerivAt_id' t).const_mul (v:ℝ)).mul (hd (n+1) t)).add
          ((hd n t).const_mul ((n+1) * (v:ℝ)))
      have hd2 := key
      rw [← e] at hd2
      rw [(hd (n+2) t).unique hd2]; push_cast; ring
  have := hrec n 0
  simpa [hf] using this

lemma integrable_pow' (v : NNReal) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) n

lemma integrable_abs_pow' (v : NNReal) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 v) :=
  integrable_pow_abs_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) n

lemma cmoment (v : NNReal) (n : ℕ) :
    ∫ x, (x : ℂ) ^ n ∂(gaussianReal 0 v) = ((∫ x, x ^ n ∂(gaussianReal 0 v) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]; push_cast; rfl

lemma integrable_poly (v : NNReal) (p : Polynomial ℂ) :
    Integrable (fun x : ℝ => p.eval (x:ℂ)) (gaussianReal 0 v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have h2 := ((integrable_pow' v n).ofReal (𝕜 := ℂ)).const_mul a
    simpa using h2

lemma stein1 (v : NNReal) (p : Polynomial ℂ) :
    ∫ x, (x:ℂ) * p.eval (x:ℂ) ∂(gaussianReal 0 v) =
      (v:ℂ) * ∫ x, (Polynomial.derivative p).eval (x:ℂ) ∂(gaussianReal 0 v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have i1 := integrable_poly v (Polynomial.X * p)
    have i2 := integrable_poly v (Polynomial.X * q)
    have i3 := integrable_poly v (Polynomial.derivative p)
    have i4 := integrable_poly v (Polynomial.derivative q)
    simp only [Polynomial.eval_mul, Polynomial.eval_X] at i1 i2
    simp only [Polynomial.eval_add, Polynomial.derivative_add, mul_add]
    rw [integral_add i1 i2, integral_add i3 i4, hp, hq, mul_add]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    rcases n with _ | k
    · simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_tsub]
      simp only [zero_mul, integral_zero, mul_zero, Polynomial.monomial_zero_right,
        Polynomial.eval_zero]
      rw [integral_mul_const]
      have : ∫ x : ℝ, (x:ℂ) ∂gaussianReal 0 v = 0 := by
        rw [integral_complex_ofReal]; simp
      rw [this, zero_mul]
    · have e1 : (fun x : ℝ => (x:ℂ) * (a * (x:ℂ) ^ (k + 1))) =
          fun x : ℝ => a * (x:ℂ) ^ (k + 2) := by
        funext x; ring
      rw [e1, integral_const_mul, cmoment, moment_rec]
      simp only [Nat.add_sub_cancel]
      rw [integral_const_mul, cmoment]
      push_cast
      ring


abbrev N2 : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (1 / 2 : NNReal)).prod (gaussianReal 0 (1 / 2 : NNReal))

def F (j k : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((p.1:ℂ) - (p.2:ℂ) * Complex.I) ^ j * ((p.1:ℂ) + (p.2:ℂ) * Complex.I) ^ k

lemma integrable_sumabs_pow (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ n) N2 := by
  have e : (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ n) =
      fun p => ∑ m ∈ Finset.range (n+1), |p.1| ^ m * |p.2| ^ (n - m) * (n.choose m : ℝ) := by
    funext p; rw [add_pow]
  rw [e]
  refine integrable_finsetSum _ (fun m _ => ?_)
  exact ((integrable_abs_pow' _ m).mul_prod (integrable_abs_pow' _ (n-m))).mul_const _

lemma norm_le_sumabs (x y : ℝ) :
    ‖(x:ℂ) - (y:ℂ) * Complex.I‖ ≤ |x| + |y| ∧ ‖(x:ℂ) + (y:ℂ) * Complex.I‖ ≤ |x| + |y| := by
  constructor
  · calc ‖(x:ℂ) - (y:ℂ) * Complex.I‖ ≤ ‖(x:ℂ)‖ + ‖(y:ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = |x| + |y| := by simp
  · calc ‖(x:ℂ) + (y:ℂ) * Complex.I‖ ≤ ‖(x:ℂ)‖ + ‖(y:ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp

lemma norm_F_le (j k : ℕ) (p : ℝ × ℝ) : ‖F j k p‖ ≤ (|p.1| + |p.2|) ^ (j + k) := by
  obtain ⟨h1, h2⟩ := norm_le_sumabs p.1 p.2
  rw [F, norm_mul, norm_pow, norm_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
    (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)

lemma continuous_F (j k : ℕ) : Continuous (F j k) := by
  unfold F; fun_prop

lemma integrable_F (j k : ℕ) : Integrable (F j k) N2 :=
  (integrable_sumabs_pow (j+k)).mono' (continuous_F j k).aestronglyMeasurable
    (ae_of_all _ (norm_F_le j k))

lemma integrable_xF (j k : ℕ) : Integrable (fun p : ℝ × ℝ => (p.1:ℂ) * F j k p) N2 := by
  refine (integrable_sumabs_pow (j+k+1)).mono' ?_ (ae_of_all _ (fun p => ?_))
  · exact (by unfold F; fun_prop :
      Continuous fun p : ℝ × ℝ => (p.1:ℂ) * F j k p).aestronglyMeasurable
  · rw [norm_mul, pow_succ', Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (by linarith [abs_nonneg p.2]) (norm_F_le j k p) (norm_nonneg _)
      (by positivity)

lemma integrable_yF (j k : ℕ) : Integrable (fun p : ℝ × ℝ => (p.2:ℂ) * F j k p) N2 := by
  refine (integrable_sumabs_pow (j+k+1)).mono' ?_ (ae_of_all _ (fun p => ?_))
  · exact (by unfold F; fun_prop :
      Continuous fun p : ℝ × ℝ => (p.2:ℂ) * F j k p).aestronglyMeasurable
  · rw [norm_mul, pow_succ', Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (by linarith [abs_nonneg p.1]) (norm_F_le j k p) (norm_nonneg _)
      (by positivity)

lemma half_coe : (((1 / 2 : NNReal) : ℝ) : ℂ) = 1 / 2 := by
  simp

lemma F_poly_x (j k : ℕ) (x y : ℝ) :
    F j k (x, y) = ((Polynomial.X - Polynomial.C ((y:ℂ) * Complex.I)) ^ j *
      (Polynomial.X + Polynomial.C ((y:ℂ) * Complex.I)) ^ k).eval (x:ℂ) := by
  simp [F]

lemma F_poly_x_deriv (j k : ℕ) (x y : ℝ) :
    (Polynomial.derivative ((Polynomial.X - Polynomial.C ((y:ℂ) * Complex.I)) ^ j *
      (Polynomial.X + Polynomial.C ((y:ℂ) * Complex.I)) ^ k)).eval (x:ℂ) =
      j * F (j-1) k (x, y) + k * F j (k-1) (x, y) := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow,
    Polynomial.derivative_X_add_C_pow, F]
  simp
  ring

lemma F_poly_y (j k : ℕ) (x y : ℝ) :
    F j k (x, y) = ((Polynomial.C (x:ℂ) - Polynomial.C Complex.I * Polynomial.X) ^ j *
      (Polynomial.C (x:ℂ) + Polynomial.C Complex.I * Polynomial.X) ^ k).eval (y:ℂ) := by
  simp [F]; ring

lemma F_poly_y_deriv (j k : ℕ) (x y : ℝ) :
    (Polynomial.derivative ((Polynomial.C (x:ℂ) - Polynomial.C Complex.I * Polynomial.X) ^ j *
      (Polynomial.C (x:ℂ) + Polynomial.C Complex.I * Polynomial.X) ^ k)).eval (y:ℂ) =
      -Complex.I * j * F (j-1) k (x, y) + Complex.I * k * F j (k-1) (x, y) := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, F]
  simp
  ring

lemma steinx (j k : ℕ) : ∫ p, (p.1:ℂ) * F j k p ∂N2 =
    (1/2 : ℂ) * (j * ∫ p, F (j-1) k p ∂N2 + k * ∫ p, F j (k-1) p ∂N2) := by
  rw [integral_prod_symm _ (integrable_xF j k)]
  have hy : ∀ y : ℝ, ∫ x, (x:ℂ) * F j k (x, y) ∂(gaussianReal 0 (1/2 : NNReal)) =
      (1/2 : ℂ) * ∫ x, ((j:ℂ) * F (j-1) k (x, y) + (k:ℂ) * F j (k-1) (x, y))
        ∂(gaussianReal 0 (1/2 : NNReal)) := by
    intro y
    simp_rw [fun x => F_poly_x j k x y]
    rw [stein1]
    simp_rw [F_poly_x_deriv]
    rw [half_coe]
  simp_rw [hy]
  have hint : Integrable (fun p : ℝ × ℝ => (j:ℂ) * F (j-1) k p + (k:ℂ) * F j (k-1) p) N2 :=
    ((integrable_F _ _).const_mul _).add ((integrable_F _ _).const_mul _)
  rw [integral_const_mul, ← integral_prod_symm _ hint, integral_add
    ((integrable_F _ _).const_mul _) ((integrable_F _ _).const_mul _),
    integral_const_mul, integral_const_mul]

lemma steiny (j k : ℕ) : ∫ p, (p.2:ℂ) * F j k p ∂N2 =
    (1/2 : ℂ) * (-Complex.I * j * ∫ p, F (j-1) k p ∂N2 + Complex.I * k * ∫ p, F j (k-1) p ∂N2) := by
  rw [integral_prod _ (integrable_yF j k)]
  have hx : ∀ x : ℝ, ∫ y, (y:ℂ) * F j k (x, y) ∂(gaussianReal 0 (1/2 : NNReal)) =
      (1/2 : ℂ) * ∫ y, (-Complex.I * (j:ℂ) * F (j-1) k (x, y) + Complex.I * (k:ℂ) * F j (k-1) (x, y))
        ∂(gaussianReal 0 (1/2 : NNReal)) := by
    intro x
    simp_rw [fun y => F_poly_y j k x y]
    rw [stein1]
    simp_rw [F_poly_y_deriv]
    rw [half_coe]
  simp_rw [hx]
  have hint : Integrable (fun p : ℝ × ℝ =>
      -Complex.I * (j:ℂ) * F (j-1) k p + Complex.I * (k:ℂ) * F j (k-1) p) N2 :=
    ((integrable_F _ _).const_mul _).add ((integrable_F _ _).const_mul _)
  rw [integral_const_mul, ← integral_prod _ hint, integral_add
    ((integrable_F _ _).const_mul _) ((integrable_F _ _).const_mul _),
    integral_const_mul, integral_const_mul]

lemma M_succ_left (j k : ℕ) : ∫ p, F (j+1) k p ∂N2 = k * ∫ p, F j (k-1) p ∂N2 := by
  have e : F (j+1) k = fun p => (p.1:ℂ) * F j k p - Complex.I * ((p.2:ℂ) * F j k p) := by
    funext p; simp only [F]; ring
  rw [e, integral_sub (integrable_xF j k) ((integrable_yF j k).const_mul _),
    integral_const_mul, steinx, steiny]
  linear_combination (1/2 : ℂ) * ((j:ℂ) * ∫ p, F (j-1) k p ∂N2 - (k:ℂ) * ∫ p, F j (k-1) p ∂N2) *
    Complex.I_sq

lemma M_succ_right (j k : ℕ) : ∫ p, F j (k+1) p ∂N2 = j * ∫ p, F (j-1) k p ∂N2 := by
  have e : F j (k+1) = fun p => (p.1:ℂ) * F j k p + Complex.I * ((p.2:ℂ) * F j k p) := by
    funext p; simp only [F]; ring
  rw [e, integral_add (integrable_xF j k) ((integrable_yF j k).const_mul _),
    integral_const_mul, steinx, steiny]
  linear_combination (1/2 : ℂ) * ((k:ℂ) * ∫ p, F j (k-1) p ∂N2 - (j:ℂ) * ∫ p, F (j-1) k p ∂N2) *
    Complex.I_sq

lemma M_eq (j k : ℕ) : ∫ p, F j k p ∂N2 = if j = k then (j.factorial : ℂ) else 0 := by
  induction j generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [F]
    · rw [M_succ_right]; simp
  | succ j ih =>
    rcases k with _ | k
    · rw [M_succ_left]; simp
    · rw [M_succ_left, Nat.add_sub_cancel, ih k]
      by_cases h : j = k
      · subst h; simp [Nat.factorial_succ]
      · simp [h]

lemma cG_eq_map : complexGaussian =
    N2.map (fun p : ℝ × ℝ => (p.1:ℂ) + (p.2:ℂ) * Complex.I) := rfl

lemma conj_w (j k : ℕ) (p : ℝ × ℝ) :
    (starRingEnd ℂ ((p.1:ℂ) + (p.2:ℂ) * Complex.I)) ^ j * ((p.1:ℂ) + (p.2:ℂ) * Complex.I) ^ k =
      F j k p := by
  have h : starRingEnd ℂ ((p.1:ℂ) + (p.2:ℂ) * Complex.I) = (p.1:ℂ) - (p.2:ℂ) * Complex.I := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [h]; rfl

lemma cG_moment (j k : ℕ) :
    ∫ z, (starRingEnd ℂ z) ^ j * z ^ k ∂complexGaussian =
      if j = k then (j.factorial : ℂ) else 0 := by
  rw [cG_eq_map, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [conj_w]
  exact M_eq j k

lemma cG_integrable (j k : ℕ) :
    Integrable (fun z => (starRingEnd ℂ z) ^ j * z ^ k) complexGaussian := by
  rw [cG_eq_map, integrable_map_measure (by fun_prop) (by fun_prop)]
  have : ((fun z => (starRingEnd ℂ z) ^ j * z ^ k) ∘
      (fun p : ℝ × ℝ => (p.1:ℂ) + (p.2:ℂ) * Complex.I)) = F j k := by
    funext p; exact conj_w j k p
  rw [this]
  exact integrable_F j k

instance : IsProbabilityMeasure complexGaussian := by
  unfold complexGaussian
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma prod_eq_prod_pow_cnt {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (f : S → ℂ) (a : Fin m → S) :
    ∏ k, f (a k) = ∏ s, f s ^ (Finset.univ.filter (fun k => a k = s)).card := by
  rw [← Finset.prod_fiberwise Finset.univ a (fun k => f (a k))]
  refine Finset.prod_congr rfl (fun s _ => ?_)
  rw [Finset.prod_congr rfl (g := fun _ => f s)
    (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]

lemma count_perm {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ} (a b : Fin m → S) :
    (∏ s, (if (Finset.univ.filter (fun k => a k = s)).card =
        (Finset.univ.filter (fun k => b k = s)).card
       then (((Finset.univ.filter (fun k => a k = s)).card).factorial : ℂ) else 0)) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => b ∘ σ = a)).card : ℂ) := by
  have hc : ∀ σ : Equiv.Perm (Fin m), ∀ s,
      (Finset.univ.filter (fun k => b (σ k) = s)).card =
        (Finset.univ.filter (fun k => b k = s)).card := by
    intro σ s
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv σ (fun k => Iff.rfl))
  by_cases h : ∀ s, (Finset.univ.filter (fun k => a k = s)).card =
      (Finset.univ.filter (fun k => b k = s)).card
  · simp only [h, if_true]
    have e : ∀ c, { k // a k = c } ≃ { k // b k = c } := fun c =>
      Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h c])
    set π : Equiv.Perm (Fin m) := Equiv.ofFiberEquiv e with hπ
    have hbπ : ∀ k, b (π k) = a k := fun k => Equiv.ofFiberEquiv_map e k
    have hab : ∀ k, a (π⁻¹ k) = b k := by
      intro k
      rw [← hbπ]
      simp
    rw [← Fintype.card_subtype]
    have key : Fintype.card {σ : Equiv.Perm (Fin m) // b ∘ σ = a} =
        Fintype.card {g : Equiv.Perm (Fin m) // a ∘ g = a} := by
      refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft π⁻¹) (fun σ => ?_))
      have : a ∘ ⇑((Equiv.mulLeft π⁻¹) σ) = b ∘ σ := by
        funext k
        simp only [Function.comp_apply, Equiv.coe_mulLeft, Equiv.Perm.coe_mul]
        exact hab (σ k)
      rw [this]
    rw [key, DomMulAct.stabilizer_card a]
    push_cast
    refine Finset.prod_congr rfl (fun s _ => ?_)
    rw [Fintype.card_subtype, h s]
  · push_neg at h
    obtain ⟨s, hs⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)]
    have : Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => b ∘ σ = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hσ
      apply hs
      rw [← hc σ s]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hσ]
      rfl
    rw [this]
    simp

abbrev muN (N : ℕ) : Measure (Fin N → Fin N → ℂ) :=
  Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => complexGaussian))

instance sf_matrix (N : ℕ) : SigmaFinite (α := Matrix (Fin N) (Fin N) ℂ)
    (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N => complexGaussian))) := by
  show SigmaFinite (muN N); infer_instance

lemma wick_one {N m : ℕ} (a b : Fin m → Fin N × Fin N) :
    Integrable (fun W : Fin N → Fin N → ℂ =>
      starRingEnd ℂ (∏ k, W (a k).1 (a k).2) * ∏ k, W (b k).1 (b k).2) (muN N) ∧
    ∫ W, starRingEnd ℂ (∏ k, W (a k).1 (a k).2) * ∏ k, W (b k).1 (b k).2 ∂(muN N) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => b ∘ σ = a)).card : ℂ) := by
  set ca : Fin N × Fin N → ℕ := fun s => (Finset.univ.filter (fun k => a k = s)).card with hca
  set cb : Fin N × Fin N → ℕ := fun s => (Finset.univ.filter (fun k => b k = s)).card with hcb
  have hpt : (fun W : Fin N → Fin N → ℂ =>
      starRingEnd ℂ (∏ k, W (a k).1 (a k).2) * ∏ k, W (b k).1 (b k).2) =
      fun W => ∏ i, ∏ j, ((starRingEnd ℂ (W i j)) ^ ca (i, j) * (W i j) ^ cb (i, j)) := by
    funext W
    rw [prod_eq_prod_pow_cnt (fun s => W s.1 s.2) a, prod_eq_prod_pow_cnt (fun s => W s.1 s.2) b]
    rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.univ_product_univ, Finset.prod_product]
    simp only [map_pow, hca, hcb]
  rw [hpt]
  constructor
  · exact Integrable.fintype_prod
      (f := fun i (w : Fin N → ℂ) => ∏ j, ((starRingEnd ℂ (w j)) ^ ca (i, j) * (w j) ^ cb (i, j)))
      (fun i => Integrable.fintype_prod
        (f := fun j (z : ℂ) => (starRingEnd ℂ z) ^ ca (i, j) * z ^ cb (i, j))
        (fun j => cG_integrable _ _))
  · rw [integral_fintype_prod_eq_prod
      (f := fun i (w : Fin N → ℂ) => ∏ j, ((starRingEnd ℂ (w j)) ^ ca (i, j) * (w j) ^ cb (i, j)))]
    rw [Finset.prod_congr rfl (fun i _ => integral_fintype_prod_eq_prod
      (f := fun j (z : ℂ) => (starRingEnd ℂ z) ^ ca (i, j) * z ^ cb (i, j)))]
    simp only [cG_moment]
    rw [← count_perm a b, ← Finset.univ_product_univ, Finset.prod_product]


lemma statePoly_eq {N m n : ℕ} (X : Op N m n) (Z : Fin 2 → Matrix (Fin N) (Fin N) ℂ) :
    statePoly X Z = ∑ p : Idx N m n × Idx N m n, X p.1 p.2 *
      ((∏ k, Z 0 (p.2.1 k) (p.1.1 k)) * (∏ l, Z 1 (p.2.2 l) (p.1.2 l))) := by
  rw [statePoly, Matrix.trace]
  conv_rhs => rw [← Finset.univ_product_univ, Finset.sum_product]
  rfl

lemma wick_two {N m n : ℕ} (p q : Idx N m n × Idx N m n) :
    Integrable (fun Z : Fin 2 → Matrix (Fin N) (Fin N) ℂ =>
      starRingEnd ℂ ((∏ k, Z 0 (p.2.1 k) (p.1.1 k)) * (∏ l, Z 1 (p.2.2 l) (p.1.2 l))) *
      ((∏ k, Z 0 (q.2.1 k) (q.1.1 k)) * (∏ l, Z 1 (q.2.2 l) (q.1.2 l)))) (matrixGaussian N) ∧
    ∫ Z, starRingEnd ℂ ((∏ k, Z 0 (p.2.1 k) (p.1.1 k)) * (∏ l, Z 1 (p.2.2 l) (p.1.2 l))) *
      ((∏ k, Z 0 (q.2.1 k) (q.1.1 k)) * (∏ l, Z 1 (q.2.2 l) (q.1.2 l))) ∂(matrixGaussian N) =
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
        (fun k => (q.2.1 k, q.1.1 k)) ∘ σ = fun k => (p.2.1 k, p.1.1 k))).card : ℂ) *
    ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
        (fun l => (q.2.2 l, q.1.2 l)) ∘ τ = fun l => (p.2.2 l, p.1.2 l))).card : ℂ) := by
  obtain ⟨hi0, he0⟩ := wick_one (N := N) (fun k => (p.2.1 k, p.1.1 k))
    (fun k => (q.2.1 k, q.1.1 k))
  obtain ⟨hi1, he1⟩ := wick_one (N := N) (fun l => (p.2.2 l, p.1.2 l))
    (fun l => (q.2.2 l, q.1.2 l))
  set G : Fin 2 → Matrix (Fin N) (Fin N) ℂ → ℂ := ![
    fun W => starRingEnd ℂ (∏ k, W (p.2.1 k) (p.1.1 k)) * ∏ k, W (q.2.1 k) (q.1.1 k),
    fun W => starRingEnd ℂ (∏ l, W (p.2.2 l) (p.1.2 l)) * ∏ l, W (q.2.2 l) (q.1.2 l)] with hG
  have hpt : (fun Z : Fin 2 → Matrix (Fin N) (Fin N) ℂ =>
      starRingEnd ℂ ((∏ k, Z 0 (p.2.1 k) (p.1.1 k)) * (∏ l, Z 1 (p.2.2 l) (p.1.2 l))) *
      ((∏ k, Z 0 (q.2.1 k) (q.1.1 k)) * (∏ l, Z 1 (q.2.2 l) (q.1.2 l)))) =
      fun Z => ∏ c, G c (Z c) := by
    funext Z
    simp only [Fin.prod_univ_two, hG, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul]
    ring
  rw [hpt]
  unfold matrixGaussian
  constructor
  · refine Integrable.fintype_prod (f := G) (fun c => ?_)
    fin_cases c
    · exact hi0
    · exact hi1
  · refine (integral_fintype_prod_eq_prod (f := G)).trans ?_
    rw [Fin.prod_univ_two]
    exact congrArg₂ (· * ·) he0 he1

lemma innerProd_wick {N m n : ℕ} (X₂ X₁ : Op N m n) :
    innerProd N m n X₂ X₁ =
      ∑ p : Idx N m n × Idx N m n, ∑ q : Idx N m n × Idx N m n,
        (starRingEnd ℂ (X₂ p.1 p.2) * X₁ q.1 q.2) *
        (((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
          (fun k => (q.2.1 k, q.1.1 k)) ∘ σ = fun k => (p.2.1 k, p.1.1 k))).card : ℂ) *
        ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
          (fun l => (q.2.2 l, q.1.2 l)) ∘ τ = fun l => (p.2.2 l, p.1.2 l))).card : ℂ)) := by
  have hpt : (fun Z : Fin 2 → Matrix (Fin N) (Fin N) ℂ => star (statePoly X₂ Z) * statePoly X₁ Z) =
      fun Z => ∑ p : Idx N m n × Idx N m n, ∑ q : Idx N m n × Idx N m n,
        (starRingEnd ℂ (X₂ p.1 p.2) * X₁ q.1 q.2) *
        (starRingEnd ℂ ((∏ k, Z 0 (p.2.1 k) (p.1.1 k)) * (∏ l, Z 1 (p.2.2 l) (p.1.2 l))) *
          ((∏ k, Z 0 (q.2.1 k) (q.1.1 k)) * (∏ l, Z 1 (q.2.2 l) (q.1.2 l)))) := by
    funext Z
    rw [statePoly_eq, statePoly_eq, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    simp only [starRingEnd_apply, star_mul']
    ring
  rw [show innerProd N m n X₂ X₁ = ∫ Z, (fun Z : Fin 2 → Matrix (Fin N) (Fin N) ℂ =>
      star (statePoly X₂ Z) * statePoly X₁ Z) Z ∂matrixGaussian N from rfl, hpt]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _
    (fun q _ => ((wick_two p q).1.const_mul _)))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [integral_finsetSum _ (fun q _ => ((wick_two p q).1.const_mul _))]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [integral_const_mul, (wick_two p q).2]

def actP {N m n : ℕ} (st : Equiv.Perm (Fin m) × Equiv.Perm (Fin n))
    (q : Idx N m n × Idx N m n) : Idx N m n × Idx N m n :=
  ((q.1.1 ∘ st.1, q.1.2 ∘ st.2), (q.2.1 ∘ st.1, q.2.2 ∘ st.2))

lemma card_mul_card_eq {N m n : ℕ} (p q : Idx N m n × Idx N m n) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
        (fun k => (q.2.1 k, q.1.1 k)) ∘ σ = fun k => (p.2.1 k, p.1.1 k))).card : ℂ) *
    ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
        (fun l => (q.2.2 l, q.1.2 l)) ∘ τ = fun l => (p.2.2 l, p.1.2 l))).card : ℂ) =
    ∑ st : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), if actP st q = p then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
  rw [ite_zero_mul_ite_zero, mul_one]
  congr 1
  simp only [actP, funext_iff, Function.comp_apply, Prod.ext_iff, forall_and]
  rw [eq_iff_iff]
  tauto

lemma innerProd_symm {N m n : ℕ} (X₂ X₁ : Op N m n)
    (hX : ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (I J : Idx N m n),
      X₂ (I.1 ∘ σ, I.2 ∘ τ) (J.1 ∘ σ, J.2 ∘ τ) = X₂ I J) :
    innerProd N m n X₂ X₁ = ((m.factorial * n.factorial : ℕ) : ℂ) * (X₂ᴴ * X₁).trace := by
  rw [innerProd_wick]
  simp_rw [card_mul_card_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have step : ∀ q : Idx N m n × Idx N m n,
      ∑ p : Idx N m n × Idx N m n, ∑ st : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
        starRingEnd ℂ (X₂ p.1 p.2) * X₁ q.1 q.2 * (if actP st q = p then 1 else 0) =
      ((m.factorial * n.factorial : ℕ) : ℂ) * (starRingEnd ℂ (X₂ q.1 q.2) * X₁ q.1 q.2) := by
    intro q
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : ∀ st : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
        starRingEnd ℂ (X₂ (actP st q).1 (actP st q).2) * X₁ q.1 q.2 =
          starRingEnd ℂ (X₂ q.1 q.2) * X₁ q.1 q.2 := by
      intro st
      simp only [actP]
      rw [hX st.1 st.2 q.1 q.2]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  simp only [step]
  rw [← Finset.mul_sum]
  congr 1
  rw [Matrix.trace, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]


lemma permOp_conj_apply {N m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (Y : Op N m n) (I J : Idx N m n) :
    (permOp N m n σ τ * Y * permOp N m n σ⁻¹ τ⁻¹) I J =
      Y (I.1 ∘ σ, I.2 ∘ τ) (J.1 ∘ σ, J.2 ∘ τ) := by
  have hP : ∀ L : Idx N m n,
      permOp N m n σ τ I L = if (I.1 ∘ σ, I.2 ∘ τ) = L then 1 else 0 := by
    intro L
    simp only [permOp, Matrix.kroneckerMap_apply, QAlgorithms.Schur.tensorPermutation,
      Matrix.of_apply]
    by_cases h1 : I.1 ∘ σ = L.1 <;> by_cases h2 : I.2 ∘ τ = L.2 <;>
      simp [Equiv.eq_comp_symm, h1, h2, Prod.ext_iff]
  have hP' : ∀ K : Idx N m n,
      permOp N m n σ⁻¹ τ⁻¹ K J = if K = (J.1 ∘ σ, J.2 ∘ τ) then 1 else 0 := by
    intro K
    simp only [permOp, Matrix.kroneckerMap_apply, QAlgorithms.Schur.tensorPermutation,
      Matrix.of_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
    by_cases h1 : K.1 = J.1 ∘ σ <;> by_cases h2 : K.2 = J.2 ∘ τ <;> simp [h1, h2, Prod.ext_iff]
  simp only [Matrix.mul_apply, hP, hP', ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma symm_of_conj {N m n : ℕ} (Y : Op N m n)
    (h : ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      permOp N m n σ τ * Y * permOp N m n σ⁻¹ τ⁻¹ = Y) :
    ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (I J : Idx N m n),
      Y (I.1 ∘ σ, I.2 ∘ τ) (J.1 ∘ σ, J.2 ∘ τ) = Y I J := by
  intro σ τ I J
  rw [← permOp_conj_apply σ τ Y I J, h σ τ]

lemma sigma_symm {N m n : ℕ} (Y : Op N m n)
    (h : ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      permOp N m n σ τ * Y * permOp N m n σ⁻¹ τ⁻¹ = Y) :
    ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (I J : Idx N m n),
      sigma Y (I.1 ∘ σ, I.2 ∘ τ) (J.1 ∘ σ, J.2 ∘ τ) = sigma Y I J := by
  intro σ τ I J
  exact symm_of_conj Y h σ τ (I.1, J.2) (J.1, I.2)


lemma trace_sigma {N m n : ℕ} (A B : Op N m n) :
    ((sigma A)ᴴ * sigma B).trace = (Aᴴ * B).trace := by
  have lhs : ((sigma A)ᴴ * sigma B).trace = ∑ p : Idx N m n × Idx N m n,
      star (A (p.2.1, p.1.2) (p.1.1, p.2.2)) * B (p.2.1, p.1.2) (p.1.1, p.2.2) := by
    rw [Matrix.trace]
    conv_rhs => rw [← Finset.univ_product_univ, Finset.sum_product]
    rfl
  have rhs : (Aᴴ * B).trace = ∑ p : Idx N m n × Idx N m n, star (A p.2 p.1) * B p.2 p.1 := by
    rw [Matrix.trace]
    conv_rhs => rw [← Finset.univ_product_univ, Finset.sum_product]
    rfl
  let e : Idx N m n × Idx N m n ≃ Idx N m n × Idx N m n :=
    { toFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      invFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  rw [lhs, rhs]
  exact Fintype.sum_equiv e _ _ (fun p => rfl)

lemma trace_offdiag {N m n : ℕ} {Γ Λ : Type*} [DecidableEq Γ] [DecidableEq Λ]
    {M : Γ → Λ → ℕ} {Q : Γ → Λ → ℕ → ℕ → Op N m n}
    (hQ : IsBranchingSystem N m n M Q) {γ : Γ} {A : Λ} {j k : ℕ}
    (hj : j < M γ A) (hk : k < M γ A) (hjk : j ≠ k) : (Q γ A k j).trace = 0 := by
  have e1 : Q γ A k j = Q γ A k j * Q γ A j j := by
    rw [hQ.mul γ A k j γ A j j hk hj hj hj]; simp
  have e2 : Q γ A j j * Q γ A k j = 0 := by
    rw [hQ.mul γ A j j γ A k j hj hj hk hj]; simp [hjk]
  rw [e1, Matrix.trace_mul_comm, e2, Matrix.trace_zero]

end P2M_4b923a35

theorem solution {N m n : ℕ} {Γ Λ : Type*}
    [DecidableEq Γ] [DecidableEq Λ]
    (M : Γ → Λ → ℕ) (Q : Γ → Λ → ℕ → ℕ → Op N m n)
    (hQ : IsBranchingSystem N m n M Q)
    (γ₁ γ₂ : Γ) (A₁ A₂ : Λ) (i₁ j₁ i₂ j₂ : ℕ)
    (hi₁ : i₁ < M γ₁ A₁) (hj₁ : j₁ < M γ₁ A₁)
    (hi₂ : i₂ < M γ₂ A₂) (hj₂ : j₂ < M γ₂ A₂) :
    innerProd N m n (sigma (Q γ₂ A₂ i₂ j₂))
      (sigma (Q γ₁ A₁ i₁ j₁)) =
    ((m.factorial * n.factorial : ℕ) : ℂ) *
      (if γ₁ = γ₂ ∧ A₁ = A₂ ∧ i₁ = i₂ ∧ j₁ = j₂
       then (Q γ₁ A₁ j₁ j₁).trace else 0) := by
  rw [P2M_4b923a35.innerProd_symm _ _
      (P2M_4b923a35.sigma_symm _ (fun σ τ => hQ.symm γ₂ A₂ i₂ j₂ σ τ hi₂ hj₂)),
    P2M_4b923a35.trace_sigma]
  congr 1
  rw [hQ.adj γ₂ A₂ i₂ j₂ hi₂ hj₂, hQ.mul γ₂ A₂ j₂ i₂ γ₁ A₁ i₁ j₁ hj₂ hi₂ hi₁ hj₁]
  by_cases h : γ₂ = γ₁ ∧ A₂ = A₁ ∧ i₂ = i₁
  · rw [if_pos h]
    obtain ⟨hγ, hA, hi⟩ := h
    subst hγ hA hi
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · rw [if_neg (by tauto)]
      exact P2M_4b923a35.trace_offdiag hQ hj₁ hj₂ hj
  · have h' : ¬(γ₁ = γ₂ ∧ A₁ = A₂ ∧ i₁ = i₂ ∧ j₁ = j₂) := by
      rintro ⟨h1, h2, h3, -⟩
      exact h ⟨h1.symm, h2.symm, h3.symm⟩
    rw [if_neg h, if_neg h', Matrix.trace_zero]
