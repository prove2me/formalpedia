-- Prove2me | solution 1 for LL_Decomp119bLeavesA2.a2_second_deriv
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T19:59:50.850226+00:00
-- url     : https://prove2.me/submissions/7b9df923-c2ba-4cac-9217-8c0b871cecdd

import Mathlib
import Definitions.hex_67.hex_a4.Def_LL_Decomp119bLeavesA2_e
import Definitions.hex_38.hex_56.Def_LL_Decomp119bLeavesA2_fhat
import Definitions.hex_94.hex_60.Def_LL_Decomp119bLeavesA2_eta2

open MeasureTheory Set Real

namespace Sol_LL_Decomp119bLeavesA2_sd

open LL_Decomp119bLeavesA2

noncomputable section

lemma a2c_eta2_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : eta2 t = 0 := by
  unfold eta2
  split_ifs with h
  · have h1 : 1 < t := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h' | h'
      · linarith
      · exact h'
    have hl : Real.log 2 < Real.log (2 * t) := Real.log_lt_log (by norm_num) (by linarith)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [abs_of_pos (by linarith)]
    rw [max_eq_right (by linarith)]
    ring
  · rfl

lemma a2c_eta2_abs_le (t : ℝ) : |eta2 t| ≤ 3 := by
  unfold eta2
  split_ifs
  · have hm0 : 0 ≤ max (Real.log 2 - |Real.log (2 * t)|) 0 := le_max_right _ _
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hm0)]
    have hm : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * t))]) (Real.log_nonneg (by norm_num))
    have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  · simp

lemma a2c_eta2_measurable : Measurable eta2 := by
  unfold eta2
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

lemma a2c_integrable (n : ℕ) :
    Integrable (fun v : ℝ => ‖v‖ ^ n * ‖((eta2 v : ℝ) : ℂ)‖) := by
  set g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ => (3 : ℝ)) with hg
  have hgi : Integrable g :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine Integrable.mono' hgi ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have := a2c_eta2_measurable
    fun_prop
  · refine Filter.Eventually.of_forall (fun v => ?_)
    by_cases hv : v ∈ Icc (0 : ℝ) 1
    · have hgv : g v = 3 := by simp only [hg, indicator_of_mem hv]
      rw [hgv]
      have hv' := hv
      simp only [mem_Icc] at hv'
      have h1 : ‖v‖ ^ n ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hv'.1]
        exact pow_le_one₀ hv'.1 hv'.2
      have h2 : ‖((eta2 v : ℝ) : ℂ)‖ ≤ 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact a2c_eta2_abs_le v
      have h3 : 0 ≤ ‖v‖ ^ n := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg ((eta2 v : ℝ) : ℂ)]
    · have hgv : g v = 0 := by simp only [hg, indicator_of_notMem hv]
      rw [hgv, a2c_eta2_eq_zero hv]
      simp

/-! ### Second derivative bound. -/

lemma e_norm (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_kc (c : ℝ) : ‖(-2 * (Real.pi : ℂ) * Complex.I * (c : ℂ))‖ = 2 * Real.pi * |c| := by
  rw [show (-2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) = ((-2 * Real.pi * c : ℝ) : ℂ) * Complex.I by
    push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

lemma hasDerivAt_e_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x => e (f x)) (2 * (Real.pi : ℂ) * Complex.I * f' * e (f x)) x := by
  unfold e
  have h := ((hf.ofReal_comp).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  convert h using 1
  ring

lemma hasDerivAt_W (c t : ℝ) :
    HasDerivAt (fun t : ℝ => e (-(c * t))) (-2 * (Real.pi : ℂ) * Complex.I * c * e (-(c * t))) t := by
  have hf : HasDerivAt (fun t : ℝ => -(c * t)) (-c) t :=
    ((hasDerivAt_id' t).const_mul c).fun_neg.congr_deriv (by ring)
  convert hasDerivAt_e_comp hf using 1
  push_cast; ring

lemma hasDerivAt_Wy (t y : ℝ) :
    HasDerivAt (fun y : ℝ => e (-(y * t))) (-2 * (Real.pi : ℂ) * Complex.I * t * e (-(y * t))) y := by
  have hf : HasDerivAt (fun y : ℝ => -(y * t)) (-t) y :=
    ((hasDerivAt_id' y).mul_const t).fun_neg.congr_deriv (by ring)
  convert hasDerivAt_e_comp hf using 1
  push_cast; ring

lemma contE (s : ℝ) : Continuous (fun y : ℝ => e (-(y * s))) := by
  unfold e; fun_prop

lemma eta2_p1 {y : ℝ} (h1 : 1 / 4 ≤ y) (h2 : y ≤ 1 / 2) : eta2 y = 4 * Real.log (4 * y) := by
  unfold eta2
  rw [if_pos (by linarith)]
  have hl : Real.log (2 * y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have e4 : Real.log (4 * y) = Real.log 2 + Real.log (2 * y) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf
  have h4 : 0 ≤ Real.log (4 * y) := Real.log_nonneg (by linarith)
  rw [abs_of_nonpos hl, max_eq_left (by linarith)]
  linarith

lemma eta2_p2 {y : ℝ} (h1 : 1 / 2 ≤ y) (h2 : y ≤ 1) : eta2 y = -4 * Real.log y := by
  unfold eta2
  rw [if_pos (by linarith)]
  have hl : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
  have e2 : Real.log (2 * y) = Real.log 2 + Real.log y := Real.log_mul (by norm_num) (by linarith)
  have hy : Real.log y ≤ 0 := Real.log_nonpos (by linarith) h2
  rw [abs_of_nonneg hl, max_eq_left (by linarith)]
  linarith

lemma eta2_zero {y : ℝ} (hy : y ∉ Icc (1 / 4 : ℝ) 1) : eta2 y = 0 := by
  unfold eta2
  split_ifs with h
  · simp only [mem_Icc, not_and_or, not_le] at hy
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases hy with hy | hy
    · have : Real.log (2 * y) < -Real.log 2 := by
        rw [← Real.log_inv]
        exact Real.log_lt_log (by linarith) (by norm_num; linarith)
      rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
      ring
    · have : Real.log 2 < Real.log (2 * y) := Real.log_lt_log (by norm_num) (by linarith)
      rw [abs_of_pos (by linarith), max_eq_right (by linarith)]
      ring
  · rfl

lemma f_integrable (t : ℝ) : Integrable (fun y : ℝ => e (-(y * t)) * ((eta2 y : ℝ) : ℂ)) := by
  have hm : AEStronglyMeasurable (fun y : ℝ => ((eta2 y : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp a2c_eta2_measurable).aestronglyMeasurable
  have hb : Integrable (fun y : ℝ => ((eta2 y : ℝ) : ℂ)) := by
    rw [← integrable_norm_iff hm]
    simpa using a2c_integrable 0
  refine Integrable.mono' hb.norm ((contE t).aestronglyMeasurable.mul hm) ?_
  exact Filter.Eventually.of_forall (fun y => by rw [norm_mul, e_norm, one_mul])

lemma fhat_split (t : ℝ) : fhat eta2 t =
    (∫ y in (1 / 4 : ℝ)..(1 / 2), e (-(y * t)) * ((4 * Real.log (4 * y) : ℝ) : ℂ)) +
    ∫ y in (1 / 2 : ℝ)..1, e (-(y * t)) * ((-4 * Real.log y : ℝ) : ℂ) := by
  have hint := f_integrable t
  unfold fhat
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 / 4 : ℝ) 1)
    (fun y hy => by rw [eta2_zero hy]; simp)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) hint.intervalIntegrable
    hint.intervalIntegrable]
  congr 1
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [eta2_p1 hy.1 hy.2]
  · apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [eta2_p2 hy.1 hy.2]

lemma ibp (a b t : ℝ) (u u' u'' : ℝ → ℝ)
    (hu : ∀ y ∈ uIcc a b, HasDerivAt u (u' y) y) (hu' : ∀ y ∈ uIcc a b, HasDerivAt u' (u'' y) y)
    (hc' : ContinuousOn u' (uIcc a b)) (hc'' : ContinuousOn u'' (uIcc a b)) :
    (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ 2 * ∫ y in a..b, e (-(y * t)) * ((u y : ℝ) : ℂ) =
      ((u b : ℝ) : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * t * e (-(b * t))) -
        ((u a : ℝ) : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * t * e (-(a * t))) -
        (((u' b : ℝ) : ℂ) * e (-(b * t)) - ((u' a : ℝ) : ℂ) * e (-(a * t))) +
        ∫ y in a..b, ((u'' y : ℝ) : ℂ) * e (-(y * t)) := by
  set k : ℂ := -2 * (Real.pi : ℂ) * Complex.I * t with hk
  have hW : ∀ y, HasDerivAt (fun y : ℝ => e (-(y * t))) (k * e (-(y * t))) y :=
    fun y => hasDerivAt_Wy t y
  have hW' : ∀ y, HasDerivAt (fun y : ℝ => k * e (-(y * t))) (k * (k * e (-(y * t)))) y :=
    fun y => (hW y).const_mul k
  have hcW := contE t
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun y => ((u y : ℝ) : ℂ)) (u' := fun y => ((u' y : ℝ) : ℂ))
    (v := fun y => k * e (-(y * t))) (v' := fun y => k * (k * e (-(y * t))))
    (fun y hy => (hu y hy).ofReal_comp) (fun y _ => hW' y)
    ((Complex.continuous_ofReal.comp_continuousOn hc').intervalIntegrable)
    ((continuous_const.mul (continuous_const.mul hcW)).intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun y => ((u' y : ℝ) : ℂ)) (u' := fun y => ((u'' y : ℝ) : ℂ))
    (v := fun y => e (-(y * t))) (v' := fun y => k * e (-(y * t)))
    (fun y hy => (hu' y hy).ofReal_comp) (fun y _ => hW y)
    ((Complex.continuous_ofReal.comp_continuousOn hc'').intervalIntegrable)
    ((continuous_const.mul hcW).intervalIntegrable _ _)
  have hL : k ^ 2 * ∫ y in a..b, e (-(y * t)) * ((u y : ℝ) : ℂ) =
      ∫ y in a..b, ((u y : ℝ) : ℂ) * (k * (k * e (-(y * t)))) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  rw [hL, h1, h2]
  ring

/-- Pieces `u₁ = 4 log (4y)` on `[1/4,1/2]` and `u₂ = -4 log y` on `[1/2,1]`. -/
lemma hd_u1 {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => 4 * Real.log (4 * y)) (4 * y⁻¹) y := by
  have hy' := hy.ne'
  have h := ((Real.hasDerivAt_log (by positivity : (4 : ℝ) * y ≠ 0)).comp y
    ((hasDerivAt_id y).const_mul 4)).const_mul 4
  exact h.congr_deriv (by field_simp <;> ring)

lemma hd_u1' {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y : ℝ => 4 * y⁻¹) (-4 * (y ^ 2)⁻¹) y :=
  ((hasDerivAt_inv hy.ne').const_mul 4).congr_deriv (by ring)

lemma hd_u2 {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y : ℝ => -4 * Real.log y) (-4 * y⁻¹) y :=
  (Real.hasDerivAt_log hy.ne').const_mul (-4)

lemma hd_u2' {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y : ℝ => -4 * y⁻¹) (4 * (y ^ 2)⁻¹) y :=
  ((hasDerivAt_inv hy.ne').const_mul (-4)).congr_deriv (by ring)

lemma pos_of_mem {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : y ∈ uIcc a b) : 0 < y := by
  rw [uIcc_of_le hab] at hy; linarith [hy.1]

lemma cont_inv_sq (c a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => c * (y ^ 2)⁻¹) (uIcc a b) :=
  continuousOn_const.mul ((continuous_pow 2).continuousOn.inv₀
    (fun y hy => pow_ne_zero 2 (pos_of_mem ha hab hy).ne'))

lemma cont_inv (c a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => c * y⁻¹) (uIcc a b) :=
  continuousOn_const.mul (continuousOn_inv₀.mono (fun y hy => (pos_of_mem ha hab hy).ne'))

def Fz (t : ℝ) : ℂ :=
  16 * e (-((1 / 4 : ℝ) * t)) - 16 * e (-((1 / 2 : ℝ) * t)) + 4 * e (-((1 : ℝ) * t)) +
    (∫ y in (1 / 4 : ℝ)..(1 / 2), (((-4) * (y ^ 2)⁻¹ : ℝ) : ℂ) * e (-(y * t))) +
    ∫ y in (1 / 2 : ℝ)..1, ((4 * (y ^ 2)⁻¹ : ℝ) : ℂ) * e (-(y * t))

lemma g_eq (t : ℝ) :
    (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ 2 * fhat eta2 t = Fz t := by
  rw [fhat_split, mul_add]
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  rw [ibp (1 / 4) (1 / 2) t (fun y => 4 * Real.log (4 * y)) (fun y => 4 * y⁻¹) (fun y => -4 * (y ^ 2)⁻¹)
      (fun y hy => hd_u1 (pos_of_mem h14 (by norm_num) hy))
      (fun y hy => hd_u1' (pos_of_mem h14 (by norm_num) hy))
      (cont_inv 4 _ _ h14 (by norm_num)) (cont_inv_sq (-4) _ _ h14 (by norm_num)),
    ibp (1 / 2) 1 t (fun y => -4 * Real.log y) (fun y => -4 * y⁻¹) (fun y => 4 * (y ^ 2)⁻¹)
      (fun y hy => hd_u2 (pos_of_mem h12 (by norm_num) hy))
      (fun y hy => hd_u2' (pos_of_mem h12 (by norm_num) hy))
      (cont_inv (-4) _ _ h12 (by norm_num)) (cont_inv_sq 4 _ _ h12 (by norm_num))]
  have l1 : Real.log (4 * (1 / 4 : ℝ)) = 0 := by norm_num
  have l2 : Real.log (4 * (1 / 2 : ℝ)) = Real.log 2 := by norm_num
  have l3 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  simp only [l1, l2, l3, Real.log_one]
  unfold Fz
  push_cast
  ring

def kk (c : ℝ) : ℂ := -2 * (Real.pi : ℂ) * Complex.I * c

lemma cont_kk : Continuous kk := by unfold kk; fun_prop

lemma norm_kk (c : ℝ) : ‖kk c‖ = 2 * Real.pi * |c| := norm_kc c

lemma hasDerivAt_W' (c t : ℝ) :
    HasDerivAt (fun t : ℝ => e (-(c * t))) (kk c * e (-(c * t))) t := hasDerivAt_W c t

lemma hasDerivAt_pint {a b : ℝ} (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc a b)) (t : ℝ) :
    HasDerivAt (fun t => ∫ y in a..b, φ y * e (-(y * t)))
      (∫ y in a..b, φ y * kk y * e (-(y * t))) t := by
  have hsub : Set.uIoc a b ⊆ uIcc a b := uIoc_subset_uIcc
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b)
    (F := fun s y => φ y * e (-(y * s)))
    (F' := fun s y => φ y * kk y * e (-(y * s)))
    (x₀ := t) (s := Set.univ) (bound := fun y => ‖φ y‖ * (2 * Real.pi * |y|))
    Filter.univ_mem
    (Filter.Eventually.of_forall (fun s =>
      ((hφ.mul (contE s).continuousOn).mono hsub).aestronglyMeasurable measurableSet_uIoc))
    ((hφ.mul (contE t).continuousOn).intervalIntegrable)
    ((((hφ.mul cont_kk.continuousOn).mul (contE t).continuousOn).mono hsub).aestronglyMeasurable
      measurableSet_uIoc)
    (Filter.Eventually.of_forall (fun y _ s _ => le_of_eq (by
      rw [norm_mul, norm_mul, norm_kk, e_norm, mul_one])))
    ((hφ.norm.mul (by fun_prop : Continuous fun y : ℝ => 2 * Real.pi * |y|).continuousOn).intervalIntegrable)
    (Filter.Eventually.of_forall (fun y _ s _ =>
      ((hasDerivAt_W y s).const_mul (φ y)).congr_deriv (by unfold kk; ring)))
  exact key.2

def φ1 (y : ℝ) : ℂ := (((-4) * (y ^ 2)⁻¹ : ℝ) : ℂ)
def φ2 (y : ℝ) : ℂ := ((4 * (y ^ 2)⁻¹ : ℝ) : ℂ)

def F1 (t : ℝ) : ℂ :=
  16 * (kk (1 / 4) * e (-((1 / 4 : ℝ) * t))) - 16 * (kk (1 / 2) * e (-((1 / 2 : ℝ) * t))) +
    4 * (kk 1 * e (-((1 : ℝ) * t))) +
    (∫ y in (1 / 4 : ℝ)..(1 / 2), φ1 y * kk y * e (-(y * t))) +
    ∫ y in (1 / 2 : ℝ)..1, φ2 y * kk y * e (-(y * t))

def F2 (t : ℝ) : ℂ :=
  16 * (kk (1 / 4) * (kk (1 / 4) * e (-((1 / 4 : ℝ) * t)))) -
    16 * (kk (1 / 2) * (kk (1 / 2) * e (-((1 / 2 : ℝ) * t)))) +
    4 * (kk 1 * (kk 1 * e (-((1 : ℝ) * t)))) +
    (∫ y in (1 / 4 : ℝ)..(1 / 2), φ1 y * kk y * kk y * e (-(y * t))) +
    ∫ y in (1 / 2 : ℝ)..1, φ2 y * kk y * kk y * e (-(y * t))

lemma cont_φ1 : ContinuousOn φ1 (uIcc (1 / 4 : ℝ) (1 / 2)) :=
  Complex.continuous_ofReal.comp_continuousOn (cont_inv_sq (-4) _ _ (by norm_num) (by norm_num))

lemma cont_φ2 : ContinuousOn φ2 (uIcc (1 / 2 : ℝ) 1) :=
  Complex.continuous_ofReal.comp_continuousOn (cont_inv_sq 4 _ _ (by norm_num) (by norm_num))

lemma hasDerivAt_Fz (t : ℝ) : HasDerivAt Fz (F1 t) t := by
  have a1 := (hasDerivAt_W' (1 / 4) t).const_mul (16 : ℂ)
  have a2 := (hasDerivAt_W' (1 / 2) t).const_mul (16 : ℂ)
  have a3 := (hasDerivAt_W' 1 t).const_mul (4 : ℂ)
  have a4 := hasDerivAt_pint φ1 cont_φ1 t
  have a5 := hasDerivAt_pint φ2 cont_φ2 t
  have h := (((a1.fun_sub a2).fun_add a3).fun_add a4).fun_add a5
  unfold Fz F1
  exact h

lemma hasDerivAt_F1 (t : ℝ) : HasDerivAt F1 (F2 t) t := by
  have a1 := ((hasDerivAt_W' (1 / 4) t).const_mul (kk (1 / 4))).const_mul (16 : ℂ)
  have a2 := ((hasDerivAt_W' (1 / 2) t).const_mul (kk (1 / 2))).const_mul (16 : ℂ)
  have a3 := ((hasDerivAt_W' 1 t).const_mul (kk 1)).const_mul (4 : ℂ)
  have a4 := hasDerivAt_pint (fun y => φ1 y * kk y) (cont_φ1.mul cont_kk.continuousOn) t
  have a5 := hasDerivAt_pint (fun y => φ2 y * kk y) (cont_φ2.mul cont_kk.continuousOn) t
  have h := (((a1.fun_sub a2).fun_add a3).fun_add a4).fun_add a5
  unfold F1 F2
  exact h

lemma F2_norm (v : ℝ) : ‖F2 v‖ ≤ 48 * Real.pi ^ 2 := by
  have hpi := Real.pi_pos
  have b1 : ‖(16 : ℂ) * (kk (1 / 4) * (kk (1 / 4) * e (-((1 / 4 : ℝ) * v))))‖ = 4 * Real.pi ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_kk, e_norm]; norm_num; ring
  have b2 : ‖(16 : ℂ) * (kk (1 / 2) * (kk (1 / 2) * e (-((1 / 2 : ℝ) * v))))‖ = 16 * Real.pi ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_kk, e_norm]; norm_num; ring
  have b3 : ‖(4 : ℂ) * (kk 1 * (kk 1 * e (-((1 : ℝ) * v))))‖ = 16 * Real.pi ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_kk, e_norm]; norm_num; ring
  have b4 : ‖∫ y in (1 / 4 : ℝ)..(1 / 2), φ1 y * kk y * kk y * e (-(y * v))‖ ≤
      16 * Real.pi ^ 2 * |(1 / 2 : ℝ) - 1 / 4| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    refine le_of_eq ?_
    rw [norm_mul, norm_mul, norm_mul, norm_kk, e_norm, φ1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hy0, abs_of_neg (by have : 0 < (y ^ 2)⁻¹ := by positivity
                                     linarith)]
    field_simp
    ring
  have b5 : ‖∫ y in (1 / 2 : ℝ)..1, φ2 y * kk y * kk y * e (-(y * v))‖ ≤
      16 * Real.pi ^ 2 * |(1 : ℝ) - 1 / 2| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    refine le_of_eq ?_
    rw [norm_mul, norm_mul, norm_mul, norm_kk, e_norm, φ2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hy0, abs_of_pos (by positivity)]
    field_simp
    ring
  unfold F2
  calc _ ≤ ‖(16 : ℂ) * (kk (1 / 4) * (kk (1 / 4) * e (-((1 / 4 : ℝ) * v))))‖ +
        ‖(16 : ℂ) * (kk (1 / 2) * (kk (1 / 2) * e (-((1 / 2 : ℝ) * v))))‖ +
        ‖(4 : ℂ) * (kk 1 * (kk 1 * e (-((1 : ℝ) * v))))‖ +
        ‖∫ y in (1 / 4 : ℝ)..(1 / 2), φ1 y * kk y * kk y * e (-(y * v))‖ +
        ‖∫ y in (1 / 2 : ℝ)..1, φ2 y * kk y * kk y * e (-(y * v))‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact norm_sub_le _ _
    _ ≤ 48 * Real.pi ^ 2 := by
          rw [b1, b2, b3]
          norm_num at b4 b5
          linarith

theorem a2_second_deriv (v : ℝ) :
    ‖deriv (deriv (fun t : ℝ => (-2 * π * Complex.I * (t : ℂ)) ^ 2 * fhat eta2 t)) v‖ ≤
      48 * π ^ 2 := by
  have hg : (fun t : ℝ => (-2 * π * Complex.I * (t : ℂ)) ^ 2 * fhat eta2 t) = Fz := funext g_eq
  rw [hg]
  have hd : deriv Fz = F1 := funext (fun t => (hasDerivAt_Fz t).deriv)
  rw [hd, (hasDerivAt_F1 v).deriv]
  exact F2_norm v

end

end Sol_LL_Decomp119bLeavesA2_sd

open LL_Decomp119bLeavesA2 in
theorem solution (v : ℝ) :
    ‖deriv (deriv (fun t : ℝ => (-2 * π * Complex.I * (t : ℂ)) ^ 2 * fhat eta2 t)) v‖ ≤
      48 * π ^ 2 := Sol_LL_Decomp119bLeavesA2_sd.a2_second_deriv v
