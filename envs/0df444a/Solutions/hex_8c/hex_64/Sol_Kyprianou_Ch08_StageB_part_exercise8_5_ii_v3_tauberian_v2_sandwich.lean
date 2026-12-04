-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T18:35:59.639348+00:00
-- url     : https://prove2.me/submissions/7ecc1661-1d67-4311-a640-1d6652e52528

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_b3.hex_0a.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_approx
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option maxHeartbeats 1600000 in
theorem solution :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (L : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  (  ∀ p : Polynomial ℝ, p.coeff 0 = 0 →
    Tendsto (fun β : ℝ => β ^ 2 * ∫ x in Set.Ioi (0 : ℝ),
        p.eval (Real.exp (-β * x)) * (f x - f 0) ∂volume) atTop
      (𝓝 (L * ∫ t in Set.Ioi (0 : ℝ), t * p.eval (Real.exp (-t)) ∂volume))) →
  Kyprianou.Ch08.HasExtendedRightSlope f (L : EReal) := by
  intro f β₀ G L hf hcont hmono hLap hK
  have hg_nonneg : ∀ x ∈ Set.Ioi (0:ℝ), 0 ≤ f x - f 0 := by
    intro x hx
    have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx.le
    linarith
  set β₁ : ℝ := max β₀ 1 + 1 with hβ₁def
  have hβ₁m : max β₀ 0 < β₁ := by
    rw [hβ₁def]
    have h1 : max β₀ (0:ℝ) ≤ max β₀ 1 := max_le_max le_rfl (by norm_num)
    linarith
  have hβ₁pos : (0:ℝ) < β₁ := by
    rw [hβ₁def]
    linarith [le_max_right β₀ (1:ℝ)]
  have hexpint : ∀ β : ℝ, 0 < β →
      ∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x) = 1 / β := by
    intro β hβ
    have h := integral_comp_mul_left_Ioi (fun x : ℝ => Real.exp (-x)) 0 hβ
    rw [mul_zero, integral_exp_neg_Ioi_zero] at h
    have hform : (∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x))
        = ∫ x in Set.Ioi (0:ℝ), Real.exp (-(β * x)) := by
      congr 1
      funext x
      congr 1
      ring
    rw [hform, h]
    simp [one_div]
  have hginteg : ∀ β : ℝ, max β₀ 0 < β →
      IntegrableOn (fun x => Real.exp (-β * x) * (f x - f 0)) (Set.Ioi (0:ℝ)) volume ∧
      (∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x) * (f x - f 0) ∂volume)
        = G β - f 0 / β := by
    intro β hβ
    have hβ0 : β₀ < β := lt_of_le_of_lt (le_max_left β₀ 0) hβ
    have hβpos : 0 < β := lt_of_le_of_lt (le_max_right β₀ 0) hβ
    obtain ⟨hIntf, hIntval⟩ := hLap β hβ0
    have hIntC : IntegrableOn (fun x => f 0 * Real.exp (-β * x)) (Set.Ioi (0:ℝ)) volume :=
      (exp_neg_integrableOn_Ioi 0 hβpos).const_mul (f 0)
    have hfun : (fun x => Real.exp (-β * x) * (f x - f 0))
        = (fun x => Real.exp (-β * x) * f x) - (fun x => f 0 * Real.exp (-β * x)) := by
      funext x
      simp [Pi.sub_apply]
      ring
    constructor
    · rw [hfun]
      exact hIntf.sub hIntC
    · have hval : ∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x) * (f x - f 0) ∂volume
          = ∫ x in Set.Ioi (0:ℝ),
            (Real.exp (-β * x) * f x - f 0 * Real.exp (-β * x)) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring)
      rw [hval, integral_sub hIntf hIntC, hIntval, integral_const_mul,
        hexpint β hβpos, mul_one_div]
  have hk_int : ∀ k : ℕ, 1 ≤ k → ∀ β : ℝ, β₁ ≤ β →
      IntegrableOn (fun x => (Real.exp (-β * x))^k * (f x - f 0))
        (Set.Ioi (0:ℝ)) volume := by
    intro k hk β hβ
    have hβpos : (0:ℝ) ≤ β := by linarith [hβ₁pos]
    have hkβ : β₁ ≤ (k:ℝ) * β := by
      calc β₁ ≤ β := hβ
      _ = 1 * β := (one_mul β).symm
      _ ≤ (k:ℝ) * β :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hβpos
    have hcontk : ContinuousOn (fun x => (Real.exp (-β * x))^k * (f x - f 0))
        (Set.Ioi (0:ℝ)) := by
      have hexp : Continuous (fun x : ℝ => Real.exp (-β * x)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hfg : ContinuousOn (fun x => f x - f 0) (Set.Ioi (0:ℝ)) :=
        (hcont.sub continuousOn_const).mono Set.Ioi_subset_Ici_self
      exact (hexp.pow k).continuousOn.mul hfg
    apply Integrable.mono' (hginteg β₁ hβ₁m).1
      (hcontk.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnn1 : (0:ℝ) ≤ (Real.exp (-β * x))^k * (f x - f 0) :=
      mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (hg_nonneg x hx)
    have hnn2 : (0:ℝ) ≤ Real.exp (-β₁ * x) * (f x - f 0) :=
      mul_nonneg (Real.exp_nonneg _) (hg_nonneg x hx)
    simp only [Real.norm_eq_abs, abs_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    apply mul_le_mul_of_nonneg_right _ (hg_nonneg x hx)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hx0 : 0 ≤ x := hx.le
    have h3 : β₁ * x ≤ (k:ℝ) * β * x := mul_le_mul_of_nonneg_right hkβ hx0
    have h4 : (k:ℝ) * (-β * x) = -((k:ℝ) * β * x) := by ring
    have h5 : -β₁ * x = -(β₁ * x) := by ring
    rw [h4, h5]
    linarith
  have heval : ∀ (q : Polynomial ℝ) (y : ℝ), q.eval y
      = ∑ k ∈ q.support, q.coeff k * y^k := by
    intro q y
    rw [Polynomial.eval_eq_sum]
    rfl
  have hq_int : ∀ (q : Polynomial ℝ) (β : ℝ), β₁ ≤ β → q.coeff 0 = 0 →
      IntegrableOn (fun x => q.eval (Real.exp (-β * x)) * (f x - f 0))
        (Set.Ioi (0:ℝ)) volume := by
    intro q β hβ hq0
    have hβm : max β₀ 0 < β := lt_of_lt_of_le hβ₁m hβ
    have heq : (fun x => q.eval (Real.exp (-β * x)) * (f x - f 0))
        = fun x => ∑ k ∈ q.support,
            q.coeff k * ((Real.exp (-β * x))^k * (f x - f 0)) := by
      funext x
      rw [heval, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [heq]
    apply integrable_finsetSum
    intro k _
    by_cases hk : k = 0
    · subst hk
      have hfun : (fun x => q.coeff 0 * ((Real.exp (-β * x))^(0:ℕ) * (f x - f 0)))
          = (fun _ => (0:ℝ)) := by
        funext x
        rw [hq0]
        simp
      rw [hfun]
      exact integrableOn_zero
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      exact (hk_int k hk1 β hβ).const_mul _
  have hXmom : ∫ t in Set.Ioi (0:ℝ), t * Real.exp (-t) ∂volume = 1 := by
    have hG : Real.Gamma (2:ℝ) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    have hcong : ∫ t in Set.Ioi (0:ℝ), t * Real.exp (-t) ∂volume
        = ∫ t in Set.Ioi (0:ℝ), t ^ ((2:ℝ) - 1) * Real.exp (-((1:ℝ) * t)) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => by
        rw [show (1:ℝ) * t = t from one_mul t, show (2:ℝ) - 1 = 1 by norm_num,
          Real.rpow_one])
    rw [hcong, Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 2 by norm_num)
      (show (0:ℝ) < 1 by norm_num), hG]
    norm_num
  have hΦX : Tendsto (fun β => β^2 * ∫ x in Set.Ioi (0:ℝ),
      Real.exp (-β * x) * (f x - f 0) ∂volume) atTop (𝓝 L) := by
    have hX0 : (Polynomial.X : Polynomial ℝ).coeff 0 = 0 := by simp
    have h := hK Polynomial.X hX0
    simpa [Polynomial.eval_X, hXmom] using h
  have hLnn : 0 ≤ L := by
    apply ge_of_tendsto hΦX
    filter_upwards [eventually_ge_atTop (max β₀ 0 + 1)] with β hβ
    have hβpos : (0:ℝ) ≤ β := by
      have : (0:ℝ) ≤ max β₀ 0 + 1 := by
        have h1 : (0:ℝ) ≤ max β₀ 0 := le_max_right β₀ 0
        linarith
      linarith
    exact mul_nonneg (pow_nonneg hβpos 2)
      (setIntegral_nonneg measurableSet_Ioi
        (fun x hx => mul_nonneg (Real.exp_nonneg _) (hg_nonneg x hx)))
  have hCbound : ∀ (q : Polynomial ℝ) (u : ℝ), u ∈ Set.Icc 0 1 →
      |q.eval u| ≤ ∑ k ∈ q.support, |q.coeff k| := by
    intro q u hu
    rw [heval q u]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun k _ => ?_))
    rw [abs_mul, abs_pow]
    have hupow : |u| ^ k ≤ 1 :=
      pow_le_one₀ (abs_nonneg u) (by rw [abs_of_nonneg hu.1]; exact hu.2)
    calc |q.coeff k| * |u| ^ k ≤ |q.coeff k| * 1 :=
          mul_le_mul_of_nonneg_left hupow (abs_nonneg _)
    _ = |q.coeff k| := mul_one _
  have hHint : ∀ β : ℝ, max β₀ 0 < β →
      IntegrableOn (fun t => Real.exp (-t) * (f (t / β) - f 0))
        (Set.Ioi (0:ℝ)) volume := by
    intro β hβ
    have hβpos : 0 < β := lt_of_le_of_lt (le_max_right β₀ 0) hβ
    have hβne : β ≠ 0 := ne_of_gt hβpos
    have hβinv : (0:ℝ) < β⁻¹ := by positivity
    have hEq : (fun t => Real.exp (-t) * (f (t / β) - f 0))
        = (fun t => Real.exp (-β * (β⁻¹ * t)) * (f (β⁻¹ * t) - f 0)) := by
      funext t
      have e1 : -β * (β⁻¹ * t) = -t := by
        calc -β * (β⁻¹ * t) = -(β * β⁻¹ * t) := by ring
        _ = -t := by rw [mul_inv_cancel₀ hβne, one_mul]
      have e2 : β⁻¹ * t = t / β := by rw [div_eq_mul_inv, mul_comm]
      rw [e1, e2]
    rw [hEq]
    have h3 : IntegrableOn (fun y => Real.exp (-β * y) * (f y - f 0))
        (Set.Ioi (β⁻¹ * 0)) volume := by
      rw [mul_zero]
      exact (hginteg β hβ).1
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun y => Real.exp (-β * y) * (f y - f 0)) (0:ℝ) hβinv).2 h3
  have hHval : ∀ β : ℝ, max β₀ 0 < β →
      (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (f (t / β) - f 0) ∂volume)
        = β * ∫ x in Set.Ioi (0:ℝ), Real.exp (-β * x) * (f x - f 0) ∂volume := by
    intro β hβ
    have hβpos : 0 < β := lt_of_le_of_lt (le_max_right β₀ 0) hβ
    have hβne : β ≠ 0 := ne_of_gt hβpos
    have hβinv : (0:ℝ) < β⁻¹ := by positivity
    have h2 := integral_comp_mul_left_Ioi
      (fun y => Real.exp (-β * y) * (f y - f 0)) (0:ℝ) hβinv
    rw [mul_zero, inv_inv, smul_eq_mul] at h2
    have hEq : (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (f (t / β) - f 0) ∂volume)
        = ∫ t in Set.Ioi (0:ℝ),
            Real.exp (-β * (β⁻¹ * t)) * (f (β⁻¹ * t) - f 0) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => by
        have e1 : -β * (β⁻¹ * t) = -t := by
          calc -β * (β⁻¹ * t) = -(β * β⁻¹ * t) := by ring
          _ = -t := by rw [mul_inv_cancel₀ hβne, one_mul]
        have e2 : β⁻¹ * t = t / β := by rw [div_eq_mul_inv, mul_comm]
        rw [e1, e2])
    rw [hEq, ← h2]
  have hJint : ∀ (q : Polynomial ℝ) (β : ℝ), β₁ ≤ β →
      IntegrableOn (fun t => Real.exp (-t) * q.eval (Real.exp (-t))
        * (f (t / β) - f 0)) (Set.Ioi (0:ℝ)) volume := by
    intro q β hβ
    have hβpos : 0 < β := lt_of_lt_of_le hβ₁pos hβ
    have hβne : β ≠ 0 := ne_of_gt hβpos
    have hFeq : (fun x => (fun t => Real.exp (-t) * q.eval (Real.exp (-t))
          * (f (t / β) - f 0)) (β * x))
        = (fun x => (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0)) := by
      funext x
      show Real.exp (-(β * x)) * q.eval (Real.exp (-(β * x)))
          * (f ((β * x) / β) - f 0)
        = (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0)
      rw [mul_div_cancel_left₀ _ hβne, Polynomial.eval_mul, Polynomial.eval_X]
      ring
    have h2 : IntegrableOn (fun x => (fun t => Real.exp (-t)
          * q.eval (Real.exp (-t)) * (f (t / β) - f 0)) (β * x))
        (Set.Ioi (0:ℝ)) volume := by
      rw [hFeq]
      exact hq_int (Polynomial.X * q) β hβ (by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
          Polynomial.eval_X]
        simp)
    have h3 := (integrableOn_Ioi_comp_mul_left_iff
      (fun t => Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0))
      (0:ℝ) hβpos).1 h2
    rwa [mul_zero] at h3
  have hJval : ∀ (q : Polynomial ℝ) (β : ℝ), β₁ ≤ β →
      β * ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval (Real.exp (-t))
          * (f (t / β) - f 0) ∂volume
        = β^2 * ∫ x in Set.Ioi (0:ℝ),
            (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0) ∂volume := by
    intro q β hβ
    have hβpos : 0 < β := lt_of_lt_of_le hβ₁pos hβ
    have hβne : β ≠ 0 := ne_of_gt hβpos
    have h2 := integral_comp_mul_left_Ioi
      (fun t => Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0))
      (0:ℝ) hβpos
    rw [mul_zero, smul_eq_mul] at h2
    have h3 : ∫ x in Set.Ioi (0:ℝ), (fun t => Real.exp (-t)
          * q.eval (Real.exp (-t)) * (f (t / β) - f 0)) (β * x) ∂volume
        = ∫ x in Set.Ioi (0:ℝ),
            (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioi (fun x _ => by
        show Real.exp (-(β * x)) * q.eval (Real.exp (-(β * x)))
            * (f ((β * x) / β) - f 0)
          = (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0)
        rw [mul_div_cancel_left₀ _ hβne, Polynomial.eval_mul, Polynomial.eval_X]
        ring)
    rw [h3] at h2
    have h2' : (∫ x in Set.Ioi (0:ℝ),
          (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0) ∂volume)
        = β⁻¹ * ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval (Real.exp (-t))
            * (f (t / β) - f 0) ∂volume := h2
    have h6 : β * ∫ x in Set.Ioi (0:ℝ),
          (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0) ∂volume
        = ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval (Real.exp (-t))
            * (f (t / β) - f 0) ∂volume := by
      calc β * ∫ x in Set.Ioi (0:ℝ),
              (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0)
                ∂volume
          = β * (β⁻¹ * ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)
              * q.eval (Real.exp (-t)) * (f (t / β) - f 0) ∂volume) := by
            rw [h2']
      _ = ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval (Real.exp (-t))
              * (f (t / β) - f 0) ∂volume :=
            mul_inv_cancel_left₀ hβne _
    rw [← h6, pow_two, ← mul_assoc]
  have hsubst : ∀ (g : ℝ → ℝ),
      (∫ x in Set.Iio (0:ℝ), Real.exp x * g (Real.exp x) ∂volume)
        = ∫ y in Set.Ioo 0 1, g y ∂volume := by
    intro g
    have h := integral_image_eq_integral_abs_deriv_smul
      (f := Real.exp) (f' := Real.exp) (s := Set.Iio (0:ℝ))
      measurableSet_Iio (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy => Real.exp_injective hxy) g
    rw [Real.image_exp_Iio, Real.exp_zero] at h
    calc (∫ x in Set.Iio (0:ℝ), Real.exp x * g (Real.exp x) ∂volume)
        = ∫ x in Set.Iio (0:ℝ), |Real.exp x| • g (Real.exp x) ∂volume :=
          setIntegral_congr_fun measurableSet_Iio (fun x _ => by
            rw [abs_of_pos (Real.exp_pos x), smul_eq_mul])
    _ = ∫ y in Set.Ioo 0 1, g y ∂volume := h.symm
  have hflip : ∀ Φ : ℝ → ℝ,
      (∫ t in Set.Ioi (0:ℝ), Φ t ∂volume)
        = ∫ x in Set.Iio (0:ℝ), Φ (-x) ∂volume := by
    intro Φ
    have h1 : (∫ x in Set.Iic (0:ℝ), Φ (-x) ∂volume)
        = ∫ t in Set.Ioi (0:ℝ), Φ t ∂volume := by
      simpa using integral_comp_neg_Iic (0:ℝ) Φ
    rw [← h1]
    exact setIntegral_congr_set (Iio_ae_eq_Iic (μ := volume)).symm
  have hbridge : ∀ (φ : ℝ → ℝ),
      (∫ t in Set.Ioi (0:ℝ), t * Real.exp (-t) * φ (Real.exp (-t)) ∂volume)
        = ∫ u in Set.Icc 0 1, (-Real.log u) * φ u ∂volume := by
    intro φ
    rw [hflip]
    have h2 : (∫ x in Set.Iio (0:ℝ),
          (-x) * Real.exp (-(-x)) * φ (Real.exp (-(-x))) ∂volume)
        = ∫ x in Set.Iio (0:ℝ),
            Real.exp x * ((-Real.log (Real.exp x)) * φ (Real.exp x)) ∂volume :=
      setIntegral_congr_fun measurableSet_Iio (fun x _ => by
        rw [neg_neg, Real.log_exp]
        ring)
    rw [show (∫ x in Set.Iio (0:ℝ),
          (fun t => t * Real.exp (-t) * φ (Real.exp (-t))) (-x) ∂volume)
        = ∫ x in Set.Iio (0:ℝ),
            (-x) * Real.exp (-(-x)) * φ (Real.exp (-(-x))) ∂volume from rfl]
    rw [h2]
    have h3 : (∫ x in Set.Iio (0:ℝ),
          Real.exp x * ((-Real.log (Real.exp x)) * φ (Real.exp x)) ∂volume)
        = ∫ y in Set.Ioo 0 1, (-Real.log y) * φ y ∂volume :=
      hsubst (fun u => (-Real.log u) * φ u)
    rw [h3]
    exact setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume))
  have hbridge2 : ∀ (ψ : ℝ → ℝ),
      (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * ψ (Real.exp (-t)) ∂volume)
        = ∫ u in Set.Icc 0 1, ψ u ∂volume := by
    intro ψ
    rw [hflip]
    have h2 : (∫ x in Set.Iio (0:ℝ),
          Real.exp (-(-x)) * ψ (Real.exp (-(-x))) ∂volume)
        = ∫ x in Set.Iio (0:ℝ), Real.exp x * ψ (Real.exp x) ∂volume :=
      setIntegral_congr_fun measurableSet_Iio (fun x _ => by rw [neg_neg])
    rw [show (∫ x in Set.Iio (0:ℝ),
          (fun t => Real.exp (-t) * ψ (Real.exp (-t))) (-x) ∂volume)
        = ∫ x in Set.Iio (0:ℝ),
            Real.exp (-(-x)) * ψ (Real.exp (-(-x))) ∂volume from rfl]
    rw [h2]
    have h3 : (∫ x in Set.Iio (0:ℝ), Real.exp x * ψ (Real.exp x) ∂volume)
        = ∫ y in Set.Ioo 0 1, ψ y ∂volume := hsubst ψ
    rw [h3]
    exact setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume))
  have hr0 : ∀ (q : Polynomial ℝ), (Polynomial.X * q).coeff 0 = 0 := by
    intro q
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
      Polynomial.eval_X]
    simp
  have hWr : ∀ (q : Polynomial ℝ),
      (∫ t in Set.Ioi (0:ℝ), t * (Polynomial.X * q).eval (Real.exp (-t)) ∂volume)
        = ∫ u in Set.Icc 0 1, (-Real.log u) * q.eval u ∂volume := by
    intro q
    have h1 : (∫ t in Set.Ioi (0:ℝ),
          t * (Polynomial.X * q).eval (Real.exp (-t)) ∂volume)
        = ∫ t in Set.Ioi (0:ℝ),
            t * Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => by
        rw [Polynomial.eval_mul, Polynomial.eval_X]
        ring)
    rw [h1]
    exact hbridge (fun u => q.eval u)
  have hΨU : ∀ (q : Polynomial ℝ), q.coeff 0 = 0 →
      Tendsto (fun β => β^2 * ∫ x in Set.Ioi (0:ℝ),
          (Polynomial.X * q).eval (Real.exp (-β * x)) * (f x - f 0) ∂volume) atTop
        (𝓝 (L * ∫ u in Set.Icc 0 1, (-Real.log u) * q.eval u ∂volume)) := by
    intro q hq
    rw [← hWr q]
    exact hK (Polynomial.X * q) (hr0 q)
  have hconst : ∀ (a b m : ℝ), a ≤ b →
      ∫ u in Set.Icc a b, m ∂volume = m * (b - a) := by
    intro a b m hab
    rw [setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.2 hab), smul_eq_mul, mul_comm]
  have hIntlog01 : IntegrableOn (fun u => -Real.log u) (Set.Icc 0 1) volume := by
    have h : IntervalIntegrable Real.log volume (0:ℝ) (1:ℝ) :=
      intervalIntegral.intervalIntegrable_log'
    have h2 : IntegrableOn Real.log (Set.Icc (0:ℝ) 1) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact h.1
    exact h2.neg
  have hlog01 : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ -Real.log u := by
    intro u hu
    have h : Real.log u ≤ 0 := Real.log_nonpos hu.1 hu.2
    linarith
  have hind : ∀ (c d t : ℝ),
      (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator (1 : ℝ → ℝ)
          (Real.exp (-t))
        = (Set.Icc c d).indicator (1 : ℝ → ℝ) t := by
    intro c d t
    by_cases ht : t ∈ Set.Icc c d
    · have hmem : Real.exp (-t) ∈ Set.Icc (Real.exp (-d)) (Real.exp (-c)) :=
        ⟨Real.exp_le_exp.2 (by linarith [ht.2]),
         Real.exp_le_exp.2 (by linarith [ht.1])⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht, Pi.one_apply,
        Pi.one_apply]
    · have hnmem : Real.exp (-t) ∉ Set.Icc (Real.exp (-d)) (Real.exp (-c)) := by
        intro hmem
        apply ht
        constructor
        · have h2 := Real.exp_le_exp.1 hmem.2
          linarith
        · have h1 := Real.exp_le_exp.1 hmem.1
          linarith
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem ht]
  have hW₀ind : ∀ (a b : ℝ), 0 < a → b ≤ 1 →
      (∫ u in Set.Icc a b, (-Real.log u) ∂volume)
        = ∫ u in Set.Icc 0 1, (-Real.log u)
            * (Set.Icc a b).indicator 1 u ∂volume := by
    intro a b ha hb1
    have hpt : ∀ u : ℝ, (-Real.log u) * (Set.Icc a b).indicator 1 u
        = (Set.Icc a b).indicator (fun u => -Real.log u) u := by
      intro u
      by_cases hu : u ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Pi.one_apply,
          mul_one]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
    have hInter : Set.Icc 0 1 ∩ Set.Icc a b = Set.Icc a b :=
      Set.inter_eq_right.2 (Set.Icc_subset_Icc ha.le hb1)
    calc (∫ u in Set.Icc a b, (-Real.log u) ∂volume)
        = ∫ u in Set.Icc 0 1 ∩ Set.Icc a b, (-Real.log u) ∂volume := by
          rw [hInter]
    _ = ∫ u in Set.Icc 0 1,
          (Set.Icc a b).indicator (fun u => -Real.log u) u ∂volume :=
        (setIntegral_indicator measurableSet_Icc).symm
    _ = ∫ u in Set.Icc 0 1, (-Real.log u)
          * (Set.Icc a b).indicator 1 u ∂volume :=
        setIntegral_congr_fun measurableSet_Icc (fun u _ => (hpt u).symm)
  have hW₀t : ∀ (c d : ℝ), 0 < c → c < d →
      (∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)), (-Real.log u) ∂volume)
        = ∫ t in Set.Icc c d, t * Real.exp (-t) ∂volume := by
    intro c d hc hcd
    have ha : (0:ℝ) < Real.exp (-d) := Real.exp_pos _
    have hb1 : Real.exp (-c) ≤ 1 := by
      have h : Real.exp (-c) ≤ Real.exp 0 :=
        Real.exp_le_exp.2 (by linarith)
      rwa [Real.exp_zero] at h
    rw [hW₀ind _ _ ha hb1, ← hbridge (fun u =>
      (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u)]
    have hpt : ∀ t : ℝ, t * Real.exp (-t)
          * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 (Real.exp (-t))
        = (Set.Icc c d).indicator (fun t => t * Real.exp (-t)) t := by
      intro t
      rw [hind c d t]
      by_cases ht : t ∈ Set.Icc c d
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply,
          mul_one]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
    have hInter : Set.Ioi (0:ℝ) ∩ Set.Icc c d = Set.Icc c d :=
      Set.inter_eq_right.2 (fun t ht => lt_of_lt_of_le hc ht.1)
    calc (∫ t in Set.Ioi (0:ℝ), t * Real.exp (-t)
          * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1
            (Real.exp (-t)) ∂volume)
        = ∫ t in Set.Ioi (0:ℝ),
            (Set.Icc c d).indicator (fun t => t * Real.exp (-t)) t ∂volume :=
          setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)
    _ = ∫ t in Set.Ioi (0:ℝ) ∩ Set.Icc c d, t * Real.exp (-t) ∂volume :=
        setIntegral_indicator measurableSet_Icc
    _ = ∫ t in Set.Icc c d, t * Real.exp (-t) ∂volume := by rw [hInter]
  have hba : ∀ (c d : ℝ), 0 < c → c < d →
      (Real.exp (-c) - Real.exp (-d))
        = ∫ t in Set.Icc c d, Real.exp (-t) ∂volume := by
    intro c d hc hcd
    have ha : (0:ℝ) < Real.exp (-d) := Real.exp_pos _
    have hb1 : Real.exp (-c) ≤ 1 := by
      have h : Real.exp (-c) ≤ Real.exp 0 :=
        Real.exp_le_exp.2 (by linarith)
      rwa [Real.exp_zero] at h
    have hInter : Set.Icc 0 1 ∩ Set.Icc (Real.exp (-d)) (Real.exp (-c))
        = Set.Icc (Real.exp (-d)) (Real.exp (-c)) :=
      Set.inter_eq_right.2 (Set.Icc_subset_Icc ha.le hb1)
    have hu1 : ∫ u in Set.Icc 0 1,
          (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u ∂volume
        = Real.exp (-c) - Real.exp (-d) := by
      calc ∫ u in Set.Icc 0 1,
            (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u ∂volume
          = ∫ u in Set.Icc 0 1 ∩ Set.Icc (Real.exp (-d)) (Real.exp (-c)),
              (1 : ℝ → ℝ) u ∂volume :=
            setIntegral_indicator measurableSet_Icc
      _ = ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)), (1:ℝ) ∂volume := by
            rw [hInter]
            exact setIntegral_congr_fun measurableSet_Icc (fun u _ => Pi.one_apply u)
      _ = Real.exp (-c) - Real.exp (-d) := by
            rw [hconst _ _ _ (by
              have h : Real.exp (-d) ≤ Real.exp (-c) :=
                Real.exp_le_exp.2 (by linarith [hcd.le])
              exact h)]
            ring
    rw [← hu1, ← hbridge2 (fun u =>
      (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u)]
    have hpt : ∀ t : ℝ, Real.exp (-t)
          * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 (Real.exp (-t))
        = (Set.Icc c d).indicator (fun t => Real.exp (-t)) t := by
      intro t
      rw [hind c d t]
      by_cases ht : t ∈ Set.Icc c d
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply,
          mul_one]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
    have hInter2 : Set.Ioi (0:ℝ) ∩ Set.Icc c d = Set.Icc c d :=
      Set.inter_eq_right.2 (fun t ht => lt_of_lt_of_le hc ht.1)
    calc (∫ t in Set.Ioi (0:ℝ), Real.exp (-t)
          * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1
            (Real.exp (-t)) ∂volume)
        = ∫ t in Set.Ioi (0:ℝ),
            (Set.Icc c d).indicator (fun t => Real.exp (-t)) t ∂volume :=
          setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)
    _ = ∫ t in Set.Ioi (0:ℝ) ∩ Set.Icc c d, Real.exp (-t) ∂volume :=
        setIntegral_indicator measurableSet_Icc
    _ = ∫ t in Set.Icc c d, Real.exp (-t) ∂volume := by rw [hInter2]
  have hW₀bounds : ∀ (c d : ℝ), 0 < c → c < d →
      c * (Real.exp (-c) - Real.exp (-d))
        ≤ ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)), (-Real.log u) ∂volume
      ∧ ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)), (-Real.log u) ∂volume
        ≤ d * (Real.exp (-c) - Real.exp (-d)) := by
    intro c d hc hcd
    have ha : (0:ℝ) < Real.exp (-d) := Real.exp_pos _
    have hab : Real.exp (-d) ≤ Real.exp (-c) :=
      Real.exp_le_exp.2 (by linarith [hcd.le])
    have hlogint : IntegrableOn (fun u => -Real.log u)
        (Set.Icc (Real.exp (-d)) (Real.exp (-c))) volume := by
      have hco : ContinuousOn (fun u => -Real.log u)
          (Set.Icc (Real.exp (-d)) (Real.exp (-c))) :=
        (Real.continuousOn_log.mono (fun u hu =>
          ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hu.1))).neg
      exact hco.integrableOn_Icc
    have hpt : ∀ u ∈ Set.Icc (Real.exp (-d)) (Real.exp (-c)),
        c ≤ -Real.log u ∧ -Real.log u ≤ d := by
      intro u hu
      have h1 : -d ≤ Real.log u := by
        have h : Real.log (Real.exp (-d)) ≤ Real.log u :=
          Real.log_le_log (Real.exp_pos _) hu.1
        rwa [Real.log_exp] at h
      have h2 : Real.log u ≤ -c := by
        have h : Real.log u ≤ Real.log (Real.exp (-c)) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hu.1) hu.2
        rwa [Real.log_exp] at h
      constructor <;> linarith
    constructor
    · calc c * (Real.exp (-c) - Real.exp (-d))
          = ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)), c ∂volume := by
            rw [hconst _ _ _ hab]
      _ ≤ ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
            (-Real.log u) ∂volume :=
          setIntegral_mono_on (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hlogint measurableSet_Icc
            (fun u hu => (hpt u hu).1)
    · calc ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
            (-Real.log u) ∂volume
          ≤ ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)), d ∂volume :=
          setIntegral_mono_on hlogint (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
            (fun u hu => (hpt u hu).2)
      _ = d * (Real.exp (-c) - Real.exp (-d)) := by
            rw [hconst _ _ _ hab]
  have hAbsInt1 : ∀ (q : Polynomial ℝ),
      IntegrableOn (fun u => |q.eval u - 1|) (Set.Icc 0 1) volume := by
    intro q
    apply Integrable.mono' (integrableOn_const (μ := volume)
      (s := Set.Icc 0 1) (C := ∑ k ∈ q.support, |q.coeff k| + 1) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    · exact AEStronglyMeasurable.norm
        ((q.continuous.measurable.sub measurable_const).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : |q.eval u - 1| ≤ |q.eval u| + |1| := abs_sub _ _
      have h2 : |q.eval u| ≤ ∑ k ∈ q.support, |q.coeff k| := hCbound q u hu
      linarith [h1, h2, (abs_one : |(1:ℝ)| = 1)]
  have hAbsInt : ∀ (q : Polynomial ℝ) (a b : ℝ),
      IntegrableOn (fun u => |q.eval u - (Set.Icc a b).indicator 1 u|)
        (Set.Icc 0 1) volume := by
    intro q a b
    apply Integrable.mono' (integrableOn_const (μ := volume)
      (s := Set.Icc 0 1) (C := ∑ k ∈ q.support, |q.coeff k| + 1) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    · exact AEStronglyMeasurable.norm
        ((q.continuous.measurable.sub
          (measurable_one.indicator measurableSet_Icc)).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : |q.eval u - (Set.Icc a b).indicator 1 u|
          ≤ |q.eval u| + |(Set.Icc a b).indicator 1 u| := abs_sub _ _
      have h2 : |q.eval u| ≤ ∑ k ∈ q.support, |q.coeff k| := hCbound q u hu
      have h3 : |(Set.Icc a b).indicator (1 : ℝ → ℝ) u| ≤ 1 := by
        by_cases hu2 : u ∈ Set.Icc a b
        · rw [Set.indicator_of_mem hu2, Pi.one_apply]
          exact abs_one.le
        · rw [Set.indicator_of_notMem hu2, abs_zero]
          exact zero_le_one
      linarith [h1, h2, h3]
  have hUbound : ∀ (q : Polynomial ℝ) (a b ε' : ℝ),
      0 < a → a < b → b ≤ 1 →
      (∫ u in Set.Icc 0 1,
        |q.eval u - (Set.Icc a b).indicator 1 u| * (-Real.log u) ∂volume) < ε' →
      |(∫ u in Set.Icc 0 1, (-Real.log u) * q.eval u ∂volume)
        - ∫ u in Set.Icc a b, (-Real.log u) ∂volume| < ε' := by
    intro q a b ε' ha hab hb1 hA4
    have hUint : IntegrableOn (fun u => (-Real.log u) * q.eval u)
        (Set.Icc 0 1) volume := by
      apply Integrable.mono' ((hIntlog01).const_mul
        (∑ k ∈ q.support, |q.coeff k|))
      · exact AEStronglyMeasurable.mul
          (Real.measurable_log.neg.aestronglyMeasurable)
          (q.continuous.measurable.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlog01 u hu)]
        rw [mul_comm (∑ k ∈ q.support, |q.coeff k|) (-Real.log u)]
        exact mul_le_mul_of_nonneg_left (hCbound q u hu) (hlog01 u hu)
    have hWindInt : IntegrableOn
        (fun u => (-Real.log u) * (Set.Icc a b).indicator 1 u)
        (Set.Icc 0 1) volume := by
      have hfun : (fun u => (-Real.log u) * (Set.Icc a b).indicator 1 u)
          = (Set.Icc a b).indicator (fun u => -Real.log u) := by
        funext u
        by_cases hu : u ∈ Set.Icc a b
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Pi.one_apply,
            mul_one]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
      rw [hfun]
      exact hIntlog01.indicator measurableSet_Icc
    have hUsub : (∫ u in Set.Icc 0 1, (-Real.log u) * q.eval u ∂volume)
        - ∫ u in Set.Icc a b, (-Real.log u) ∂volume
        = ∫ u in Set.Icc 0 1,
            (-Real.log u) * (q.eval u - (Set.Icc a b).indicator 1 u) ∂volume := by
      rw [hW₀ind a b ha hb1, ← integral_sub hUint hWindInt]
      exact setIntegral_congr_fun measurableSet_Icc (fun u _ => by ring)
    rw [hUsub]
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Icc 0 1))
      (f := fun u => (-Real.log u) * (q.eval u - (Set.Icc a b).indicator 1 u))
    rw [Real.norm_eq_abs] at hnorm
    refine lt_of_le_of_lt (le_trans hnorm ?_) hA4
    have hcong : ∫ u in Set.Icc 0 1,
          ‖(-Real.log u) * (q.eval u - (Set.Icc a b).indicator 1 u)‖ ∂volume
        = ∫ u in Set.Icc 0 1,
            |q.eval u - (Set.Icc a b).indicator 1 u| * (-Real.log u) ∂volume :=
      setIntegral_congr_fun measurableSet_Icc (fun u hu => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlog01 u hu)]
        ring)
    exact le_of_eq hcong
  have hmass_lo : ∀ (q : Polynomial ℝ) (a b ε' : ℝ),
      0 < a → a < b → b ≤ 1 →
      (∫ u in Set.Icc 0 1,
        |q.eval u - (Set.Icc a b).indicator 1 u| ∂volume) < ε' →
      (b - a) - ε' < ∫ u in Set.Icc a b, q.eval u ∂volume := by
    intro q a b ε' ha hab hb1 hA3
    have hconst1 : ∫ u in Set.Icc a b, (1:ℝ) ∂volume = b - a := by
      rw [hconst a b 1 hab.le]
      ring
    have h1 : (∫ u in Set.Icc a b, q.eval u ∂volume) - (b - a)
        = ∫ u in Set.Icc a b, (q.eval u - 1) ∂volume := by
      rw [← hconst1]
      exact (integral_sub q.continuous.integrableOn_Icc
        (integrableOn_const (μ := volume) (s := Set.Icc a b)
          (C := (1:ℝ)) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))).symm
    have h2 : |∫ u in Set.Icc a b, (q.eval u - 1) ∂volume|
        ≤ ∫ u in Set.Icc a b, |q.eval u - 1| ∂volume := by
      have hnorm := norm_integral_le_integral_norm
        (μ := volume.restrict (Set.Icc a b)) (f := fun u => q.eval u - 1)
      rw [Real.norm_eq_abs] at hnorm
      refine le_trans hnorm (le_of_eq ?_)
      exact setIntegral_congr_fun measurableSet_Icc
        (fun u _ => Real.norm_eq_abs _)
    have h4 : ∫ u in Set.Icc a b, |q.eval u - 1| ∂volume
        ≤ ∫ u in Set.Icc 0 1,
            |q.eval u - (Set.Icc a b).indicator 1 u| ∂volume := by
      have hInter : Set.Icc 0 1 ∩ Set.Icc a b = Set.Icc a b :=
        Set.inter_eq_right.2 (Set.Icc_subset_Icc ha.le hb1)
      have h5 : ∫ u in Set.Icc a b, |q.eval u - 1| ∂volume
          = ∫ u in Set.Icc 0 1,
              (Set.Icc a b).indicator (fun u => |q.eval u - 1|) u ∂volume := by
        calc ∫ u in Set.Icc a b, |q.eval u - 1| ∂volume
            = ∫ u in Set.Icc 0 1 ∩ Set.Icc a b, |q.eval u - 1| ∂volume := by
              rw [hInter]
        _ = ∫ u in Set.Icc 0 1,
              (Set.Icc a b).indicator (fun u => |q.eval u - 1|) u ∂volume :=
            (setIntegral_indicator measurableSet_Icc).symm
      rw [h5]
      apply setIntegral_mono_on
        (IntegrableOn.indicator (hAbsInt1 q) measurableSet_Icc)
        (hAbsInt q a b) measurableSet_Icc
      intro u _
      by_cases hu : u ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Pi.one_apply]
      · rw [Set.indicator_of_notMem hu]
        exact abs_nonneg _
    linarith [h1, h2, h4, hA3, abs_le.1 h2]
  have hmass_hi : ∀ (q : Polynomial ℝ) (a b ε' : ℝ),
      0 < a → a < b → b ≤ 1 →
      (∀ u ∈ Set.Icc 0 1, q.eval u ≤ (Set.Icc a b).indicator 1 u + ε') →
      ∫ u in Set.Icc a b, q.eval u ∂volume ≤ (1 + ε') * (b - a) := by
    intro q a b ε' ha hab hb1 hle
    have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc ha.le hb1
    calc ∫ u in Set.Icc a b, q.eval u ∂volume
        ≤ ∫ u in Set.Icc a b, (1 + ε') ∂volume :=
          setIntegral_mono_on q.continuous.integrableOn_Icc
            (integrableOn_const (μ := volume) (s := Set.Icc a b)
              (C := (1 + ε')) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc (fun u hu => by
              have h := hle u (hsub hu)
              rw [Set.indicator_of_mem hu, Pi.one_apply] at h
              linarith)
    _ = (1 + ε') * (b - a) := hconst a b _ hab.le
  have hwinmass : ∀ (q : Polynomial ℝ) (c d : ℝ), 0 < c →
      (∫ t in Set.Icc c d, Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume)
        = ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)), q.eval u ∂volume := by
    intro q c d hc
    have hb1 : Real.exp (-c) ≤ 1 := by
      have h : Real.exp (-c) ≤ Real.exp 0 :=
        Real.exp_le_exp.2 (by linarith)
      rwa [Real.exp_zero] at h
    have h1 : ∫ u in Set.Icc 0 1,
          q.eval u * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u
            ∂volume
        = ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
            q.eval u ∂volume := by
      have hpt : ∀ u : ℝ, q.eval u
            * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u
          = (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator
              (fun u => q.eval u) u := by
        intro u
        by_cases hu : u ∈ Set.Icc (Real.exp (-d)) (Real.exp (-c))
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Pi.one_apply,
            mul_one]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
      calc ∫ u in Set.Icc 0 1, q.eval u
              * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u
              ∂volume
          = ∫ u in Set.Icc 0 1,
              (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator
                (fun u => q.eval u) u ∂volume :=
            setIntegral_congr_fun measurableSet_Icc (fun u _ => hpt u)
      _ = ∫ u in Set.Icc 0 1
              ∩ Set.Icc (Real.exp (-d)) (Real.exp (-c)), q.eval u ∂volume :=
            setIntegral_indicator measurableSet_Icc
      _ = ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
              q.eval u ∂volume := by
            rw [Set.inter_eq_right.2 (Set.Icc_subset_Icc
              (Real.exp_pos _).le hb1)]
    have h2 : ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)
          * (fun u => q.eval u
              * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u)
            (Real.exp (-t)) ∂volume
        = ∫ t in Set.Icc c d,
            Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume := by
      have hpt : ∀ t : ℝ, Real.exp (-t) * (q.eval (Real.exp (-t))
            * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1
              (Real.exp (-t)))
          = (Set.Icc c d).indicator
              (fun t => Real.exp (-t) * q.eval (Real.exp (-t))) t := by
        intro t
        rw [hind c d t]
        by_cases ht : t ∈ Set.Icc c d
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply,
            mul_one]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
          simp
      have hInter : Set.Ioi (0:ℝ) ∩ Set.Icc c d = Set.Icc c d :=
        Set.inter_eq_right.2 (fun t ht => lt_of_lt_of_le hc ht.1)
      calc ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)
              * (q.eval (Real.exp (-t))
                * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1
                  (Real.exp (-t))) ∂volume
          = ∫ t in Set.Ioi (0:ℝ),
              (Set.Icc c d).indicator
                (fun t => Real.exp (-t) * q.eval (Real.exp (-t))) t ∂volume :=
            setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)
      _ = ∫ t in Set.Ioi (0:ℝ) ∩ Set.Icc c d,
              Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume :=
            setIntegral_indicator measurableSet_Icc
      _ = ∫ t in Set.Icc c d,
              Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume := by
            rw [hInter]
    rw [← h1, ← hbridge2 (fun u => q.eval u
      * (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u)]
    exact h2.symm
  have hgdiff : ∀ (β : ℝ) (t : ℝ), β₁ ≤ β → t ∈ Set.Ioi (0:ℝ) →
      0 ≤ f (t / β) - f 0 := by
    intro β t hβ ht
    have hβpos : 0 < β := lt_of_lt_of_le hβ₁pos hβ
    have h1 : (0:ℝ) ≤ t / β := div_nonneg (le_of_lt ht) hβpos.le
    exact sub_nonneg.2 (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h1) h1)
  have hJnn : ∀ (q : Polynomial ℝ) (β : ℝ), β₁ ≤ β →
      (∀ u ∈ Set.Icc 0 1, 0 ≤ q.eval u) →
      ∀ t ∈ Set.Ioi (0:ℝ), 0 ≤ Real.exp (-t) * q.eval (Real.exp (-t))
        * (f (t / β) - f 0) := by
    intro q β hβ hqnn t ht
    have hexp_mem : Real.exp (-t) ∈ Set.Icc 0 1 :=
      ⟨le_of_lt (Real.exp_pos _), by
        have h : Real.exp (-t) ≤ Real.exp 0 :=
          Real.exp_le_exp.2 (by linarith [Set.mem_Ioi.1 ht])
        rwa [Real.exp_zero] at h⟩
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hqnn _ hexp_mem))
      (hgdiff β t hβ ht)
  have hJge : ∀ (q : Polynomial ℝ) (β : ℝ) (c d : ℝ), β₁ ≤ β →
      0 < c → c ≤ d → (∀ u ∈ Set.Icc 0 1, 0 ≤ q.eval u) → q.coeff 0 = 0 →
      (∫ t in Set.Icc c d, Real.exp (-t) * q.eval (Real.exp (-t))
        * (f (t / β) - f 0) ∂volume)
      ≤ ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval (Real.exp (-t))
          * (f (t / β) - f 0) ∂volume := by
    intro q β c d hβ hc hcd hqnn hq0
    have hsub : Set.Icc c d ⊆ Set.Ioi (0:ℝ) :=
      fun t ht => lt_of_lt_of_le hc ht.1
    have hunion : Set.Icc c d ∪ (Set.Ioi (0:ℝ) \ Set.Icc c d)
        = Set.Ioi (0:ℝ) := by
      ext t
      simp only [Set.mem_union, Set.mem_diff, Set.mem_Ioi, Set.mem_Icc]
      constructor
      · rintro (h | h)
        · exact lt_of_lt_of_le hc h.1
        · exact h.1
      · intro ht
        by_cases h : c ≤ t ∧ t ≤ d
        · exact Or.inl h
        · exact Or.inr ⟨ht, h⟩
    have hdisj : Disjoint (Set.Icc c d) (Set.Ioi (0:ℝ) \ Set.Icc c d) :=
      Set.disjoint_left.2 (fun x hx1 hx2 => hx2.2 hx1)
    have hsum := setIntegral_union hdisj (measurableSet_Ioi.diff measurableSet_Icc)
      ((hJint q β hβ).mono_set hsub)
      ((hJint q β hβ).mono_set Set.diff_subset)
    rw [hunion] at hsum
    have hnn : 0 ≤ ∫ t in Set.Ioi (0:ℝ) \ Set.Icc c d,
        Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0) ∂volume :=
      setIntegral_nonneg (measurableSet_Ioi.diff measurableSet_Icc)
        (fun t ht => hJnn q β hβ hqnn t ht.1)
    linarith
  have hJwin : ∀ (q : Polynomial ℝ) (β : ℝ) (c d : ℝ), β₁ ≤ β →
      0 < c → c ≤ d → (∀ u ∈ Set.Icc 0 1, 0 ≤ q.eval u) → q.coeff 0 = 0 →
      (f (c / β) - f 0) * ∫ t in Set.Icc c d,
          Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume
      ≤ ∫ t in Set.Icc c d, Real.exp (-t) * q.eval (Real.exp (-t))
          * (f (t / β) - f 0) ∂volume := by
    intro q β c d hβ hc hcd hqnn hq0
    have hβpos : 0 < β := lt_of_lt_of_le hβ₁pos hβ
    have hsub : Set.Icc c d ⊆ Set.Ioi (0:ℝ) :=
      fun t ht => lt_of_lt_of_le hc ht.1
    have hFint : IntegrableOn
        (fun t => Real.exp (-t) * q.eval (Real.exp (-t)))
        (Set.Icc c d) volume :=
      ((Real.continuous_exp.comp continuous_neg).mul
        (q.continuous.comp
          (Real.continuous_exp.comp continuous_neg))).integrableOn_Icc
    have hmono' : ∀ t ∈ Set.Icc c d,
        (f (c / β) - f 0) * (Real.exp (-t) * q.eval (Real.exp (-t)))
        ≤ Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0) := by
      intro t ht
      have hexp_mem : Real.exp (-t) ∈ Set.Icc 0 1 :=
        ⟨le_of_lt (Real.exp_pos _), by
          have h : Real.exp (-t) ≤ Real.exp 0 :=
            Real.exp_le_exp.2 (by linarith [ht.1, hc.le])
          rwa [Real.exp_zero] at h⟩
      have hFnn : 0 ≤ Real.exp (-t) * q.eval (Real.exp (-t)) :=
        mul_nonneg (Real.exp_nonneg _) (hqnn _ hexp_mem)
      have hle : f (c / β) - f 0 ≤ f (t / β) - f 0 := by
        apply sub_le_sub_right _ (f 0)
        apply hmono
          (Set.mem_Ici.2 (div_nonneg hc.le hβpos.le))
          (Set.mem_Ici.2 (div_nonneg (by linarith [ht.1, hc.le]) hβpos.le))
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right ht.1 (inv_nonneg.2 hβpos.le)
      calc (f (c / β) - f 0) * (Real.exp (-t) * q.eval (Real.exp (-t)))
          = (Real.exp (-t) * q.eval (Real.exp (-t))) * (f (c / β) - f 0) := by
            ring
      _ ≤ (Real.exp (-t) * q.eval (Real.exp (-t))) * (f (t / β) - f 0) :=
          mul_le_mul_of_nonneg_left hle hFnn
      _ = Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0) := by
            ring
    calc (f (c / β) - f 0) * ∫ t in Set.Icc c d,
            Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume
        = ∫ t in Set.Icc c d,
            (f (c / β) - f 0)
              * (Real.exp (-t) * q.eval (Real.exp (-t))) ∂volume :=
          (integral_const_mul _ _).symm
    _ ≤ ∫ t in Set.Icc c d, Real.exp (-t) * q.eval (Real.exp (-t))
            * (f (t / β) - f 0) ∂volume :=
          setIntegral_mono_on (hFint.const_mul _)
            ((hJint q β hβ).mono_set hsub) measurableSet_Icc hmono'
  have hJwin_hi : ∀ (q : Polynomial ℝ) (β : ℝ) (c d : ℝ), β₁ ≤ β →
      0 < c → c ≤ d → (∀ u ∈ Set.Icc 0 1, 0 ≤ q.eval u) → q.coeff 0 = 0 →
      ∫ t in Set.Icc c d, Real.exp (-t) * q.eval (Real.exp (-t))
          * (f (t / β) - f 0) ∂volume
      ≤ (f (d / β) - f 0) * ∫ t in Set.Icc c d,
          Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume := by
    intro q β c d hβ hc hcd hqnn hq0
    have hβpos : 0 < β := lt_of_lt_of_le hβ₁pos hβ
    have hsub : Set.Icc c d ⊆ Set.Ioi (0:ℝ) :=
      fun t ht => lt_of_lt_of_le hc ht.1
    have hFint : IntegrableOn
        (fun t => Real.exp (-t) * q.eval (Real.exp (-t)))
        (Set.Icc c d) volume :=
      ((Real.continuous_exp.comp continuous_neg).mul
        (q.continuous.comp
          (Real.continuous_exp.comp continuous_neg))).integrableOn_Icc
    have hmono' : ∀ t ∈ Set.Icc c d,
        Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0)
        ≤ (f (d / β) - f 0)
            * (Real.exp (-t) * q.eval (Real.exp (-t))) := by
      intro t ht
      have hexp_mem : Real.exp (-t) ∈ Set.Icc 0 1 :=
        ⟨le_of_lt (Real.exp_pos _), by
          have h : Real.exp (-t) ≤ Real.exp 0 :=
            Real.exp_le_exp.2 (by linarith [ht.1, hc.le])
          rwa [Real.exp_zero] at h⟩
      have hFnn : 0 ≤ Real.exp (-t) * q.eval (Real.exp (-t)) :=
        mul_nonneg (Real.exp_nonneg _) (hqnn _ hexp_mem)
      have hle : f (t / β) - f 0 ≤ f (d / β) - f 0 := by
        apply sub_le_sub_right _ (f 0)
        apply hmono
          (Set.mem_Ici.2 (div_nonneg (by linarith [ht.1, hc.le]) hβpos.le))
          (Set.mem_Ici.2 (div_nonneg (by linarith [ht.2, hcd, hc.le]) hβpos.le))
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right ht.2 (inv_nonneg.2 hβpos.le)
      calc Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0)
          = (Real.exp (-t) * q.eval (Real.exp (-t))) * (f (t / β) - f 0) := by
            ring
      _ ≤ (Real.exp (-t) * q.eval (Real.exp (-t))) * (f (d / β) - f 0) :=
          mul_le_mul_of_nonneg_left hle hFnn
      _ = (f (d / β) - f 0)
            * (Real.exp (-t) * q.eval (Real.exp (-t))) := by ring
    calc ∫ t in Set.Icc c d, Real.exp (-t) * q.eval (Real.exp (-t))
            * (f (t / β) - f 0) ∂volume
        ≤ ∫ t in Set.Icc c d,
            (f (d / β) - f 0)
              * (Real.exp (-t) * q.eval (Real.exp (-t))) ∂volume :=
          setIntegral_mono_on ((hJint q β hβ).mono_set hsub)
            (hFint.const_mul _) measurableSet_Icc hmono'
    _ = (f (d / β) - f 0) * ∫ t in Set.Icc c d,
            Real.exp (-t) * q.eval (Real.exp (-t)) ∂volume :=
          integral_const_mul _ _
  have hJoff : ∀ (q : Polynomial ℝ) (β : ℝ) (c d ε' : ℝ), β₁ ≤ β →
      0 < c → c ≤ d → 0 ≤ ε' → (∀ u ∈ Set.Icc 0 1, 0 ≤ q.eval u) →
      (∀ u ∈ Set.Icc 0 1, q.eval u
        ≤ (Set.Icc (Real.exp (-d)) (Real.exp (-c))).indicator 1 u + ε') →
      q.coeff 0 = 0 →
      (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * q.eval (Real.exp (-t))
          * (f (t / β) - f 0) ∂volume)
      ≤ (∫ t in Set.Icc c d, Real.exp (-t) * q.eval (Real.exp (-t))
            * (f (t / β) - f 0) ∂volume)
        + ∫ t in Set.Ioi (0:ℝ),
            ε' * (Real.exp (-t) * (f (t / β) - f 0)) ∂volume := by
    intro q β c d ε' hβ hc hcd hε' hqnn hqle hq0
    have hβm : max β₀ 0 < β := lt_of_lt_of_le hβ₁m hβ
    have hsub : Set.Icc c d ⊆ Set.Ioi (0:ℝ) :=
      fun t ht => lt_of_lt_of_le hc ht.1
    have hunion : Set.Icc c d ∪ (Set.Ioi (0:ℝ) \ Set.Icc c d)
        = Set.Ioi (0:ℝ) := by
      ext t
      simp only [Set.mem_union, Set.mem_diff, Set.mem_Ioi, Set.mem_Icc]
      constructor
      · rintro (h | h)
        · exact lt_of_lt_of_le hc h.1
        · exact h.1
      · intro ht
        by_cases h : c ≤ t ∧ t ≤ d
        · exact Or.inl h
        · exact Or.inr ⟨ht, h⟩
    have hdisj : Disjoint (Set.Icc c d) (Set.Ioi (0:ℝ) \ Set.Icc c d) :=
      Set.disjoint_left.2 (fun x hx1 hx2 => hx2.2 hx1)
    have hsum := setIntegral_union hdisj (measurableSet_Ioi.diff measurableSet_Icc)
      ((hJint q β hβ).mono_set hsub)
      ((hJint q β hβ).mono_set Set.diff_subset)
    rw [hunion] at hsum
    have hMint : IntegrableOn
        (fun t => ε' * (Real.exp (-t) * (f (t / β) - f 0)))
        (Set.Ioi (0:ℝ)) volume := (hHint β hβm).const_mul ε'
    have hsumM := setIntegral_union hdisj (measurableSet_Ioi.diff measurableSet_Icc)
      (hMint.mono_set hsub) (hMint.mono_set Set.diff_subset)
    rw [hunion] at hsumM
    have hMwin_nn : 0 ≤ ∫ t in Set.Icc c d,
        ε' * (Real.exp (-t) * (f (t / β) - f 0)) ∂volume :=
      setIntegral_nonneg measurableSet_Icc (fun t ht =>
        mul_nonneg hε' (mul_nonneg (Real.exp_nonneg _)
          (hgdiff β t hβ (hsub ht))))
    have hoff : ∫ t in Set.Ioi (0:ℝ) \ Set.Icc c d,
          Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0) ∂volume
        ≤ ∫ t in Set.Ioi (0:ℝ) \ Set.Icc c d,
            ε' * (Real.exp (-t) * (f (t / β) - f 0)) ∂volume := by
      apply setIntegral_mono_on ((hJint q β hβ).mono_set Set.diff_subset)
        (hMint.mono_set Set.diff_subset)
        (measurableSet_Ioi.diff measurableSet_Icc)
      intro t ht
      have htIoi := ht.1
      have htnot := ht.2
      have hmem : Real.exp (-t)
          ∉ Set.Icc (Real.exp (-d)) (Real.exp (-c)) := by
        intro hmem
        apply htnot
        constructor
        · have h2 := Real.exp_le_exp.1 hmem.2
          linarith
        · have h1 := Real.exp_le_exp.1 hmem.1
          linarith
      have hqle' : q.eval (Real.exp (-t)) ≤ ε' := by
        have hexp_mem : Real.exp (-t) ∈ Set.Icc 0 1 :=
          ⟨le_of_lt (Real.exp_pos _), by
            have hh : Real.exp (-t) ≤ Real.exp 0 :=
              Real.exp_le_exp.2 (by linarith [Set.mem_Ioi.1 htIoi])
            rwa [Real.exp_zero] at hh⟩
        have h := hqle _ hexp_mem
        rw [Set.indicator_of_notMem hmem] at h
        simpa using h
      have hEdiff : 0 ≤ Real.exp (-t) * (f (t / β) - f 0) :=
        mul_nonneg (Real.exp_nonneg _) (hgdiff β t hβ htIoi)
      calc Real.exp (-t) * q.eval (Real.exp (-t)) * (f (t / β) - f 0)
          = q.eval (Real.exp (-t))
              * (Real.exp (-t) * (f (t / β) - f 0)) := by ring
      _ ≤ ε' * (Real.exp (-t) * (f (t / β) - f 0)) :=
          mul_le_mul_of_nonneg_right hqle' hEdiff
    linarith
  have hHup : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ B : ℝ, ∀ β : ℝ, B ≤ β →
        (f ((1 - δ) / β) - f 0) / ((1 - δ) / β) ≤ L * (1 + δ) / (1 - δ) + δ := by
    intro δ hδ hδ2
    set c : ℝ := 1 - δ with hc_def
    set d : ℝ := 1 + δ with hd_def
    have hc : 0 < c := by rw [hc_def]; linarith
    have hcd : c < d := by rw [hc_def, hd_def]; linarith
    have hd2 : d ≤ 2 := by rw [hd_def]; linarith
    have hb1' : Real.exp (-c) < 1 := by
      have h : Real.exp (-c) < Real.exp 0 :=
        Real.exp_lt_exp.2 (by rw [hc_def]; linarith)
      rwa [Real.exp_zero] at h
    have hB : (0:ℝ) < Real.exp (-c) - Real.exp (-d) :=
      sub_pos.2 (Real.exp_lt_exp.2 (by linarith [hcd]))
    obtain ⟨hW₀lo, hW₀hi⟩ := hW₀bounds c d hc hcd
    set W₀ : ℝ := ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
      (-Real.log u) ∂volume with hW₀_def
    have hW₀pos : 0 < W₀ := lt_of_lt_of_le (mul_pos hc hB) hW₀lo
    set ε' : ℝ := min (W₀ / 2)
      (min ((Real.exp (-c) - Real.exp (-d)) / 2)
        (δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (L + 1)))) with hε'_def
    have hL1 : (0:ℝ) < L + 1 := by linarith [hLnn]
    have hε'pos : 0 < ε' := by
      rw [hε'_def]
      apply lt_min
      · linarith [hW₀pos]
      · apply lt_min
        · linarith [hB]
        · exact div_pos (mul_pos hδ hB) (by positivity)
    have hε'B : ε' ≤ (Real.exp (-c) - Real.exp (-d)) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hε'L : ε' * (L + 1) ≤ δ * (Real.exp (-c) - Real.exp (-d)) / 16 := by
      have h1 : ε' ≤ δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (L + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      calc ε' * (L + 1)
          ≤ (δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (L + 1))) * (L + 1) :=
            mul_le_mul_of_nonneg_right h1 hL1.le
      _ = δ * (Real.exp (-c) - Real.exp (-d)) / 16 := by
            field_simp
    obtain ⟨p, hp0, hpnn, hple, hA3, hA4⟩ :=
      Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_approx
        (Real.exp (-d)) (Real.exp (-c)) ε' (Real.exp_pos _)
        (Real.exp_lt_exp.2 (by linarith [hcd])) hb1' hε'pos
    set U : ℝ := ∫ u in Set.Icc 0 1, (-Real.log u) * p.eval u ∂volume
      with hU_def
    have hUabs : |U - W₀| < ε' :=
      hUbound p (Real.exp (-d)) (Real.exp (-c)) ε' (Real.exp_pos _)
        (Real.exp_lt_exp.2 (by linarith [hcd])) hb1'.le hA4
    have hUhi : U ≤ W₀ + ε' := by
      have h := (abs_lt.1 hUabs).2
      linarith
    have hmass : (Real.exp (-c) - Real.exp (-d)) - ε'
        < ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
            p.eval u ∂volume :=
      hmass_lo p (Real.exp (-d)) (Real.exp (-c)) ε' (Real.exp_pos _)
        (Real.exp_lt_exp.2 (by linarith [hcd])) hb1'.le hA3
    obtain ⟨B₁, hB₁⟩ := Metric.tendsto_atTop.1 (hΨU p hp0)
      (δ * ((Real.exp (-c) - Real.exp (-d)) - ε') / 8)
      (div_pos (mul_pos hδ (by linarith [hε'B, hB])) (by norm_num))
    refine ⟨max B₁ β₁, fun β hβ => ?_⟩
    have hβ1 : β₁ ≤ β := le_trans (le_max_right _ _) hβ
    have hβB₁ : B₁ ≤ β := le_trans (le_max_left _ _) hβ
    have hβpos : 0 < β := lt_of_lt_of_le hβ₁pos hβ1
    have hβne : β ≠ 0 := ne_of_gt hβpos
    have hΨβ := hB₁ β hβB₁
    rw [Real.dist_eq] at hΨβ
    have hΨle : β^2 * ∫ x in Set.Ioi (0:ℝ),
          (Polynomial.X * p).eval (Real.exp (-β * x)) * (f x - f 0) ∂volume
        ≤ L * U + δ * ((Real.exp (-c) - Real.exp (-d)) - ε') / 8 := by
      have h := (abs_lt.1 hΨβ).2
      linarith
    have hgnn : 0 ≤ f (c / β) - f 0 := by
      have h1 : (0:ℝ) ≤ c / β := div_nonneg hc.le hβpos.le
      exact sub_nonneg.2 (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h1) h1)
    have hkey : β * ((f (c / β) - f 0)
          * ((Real.exp (-c) - Real.exp (-d)) - ε'))
        ≤ L * U + δ * ((Real.exp (-c) - Real.exp (-d)) - ε') / 8 := by
      calc β * ((f (c / β) - f 0)
              * ((Real.exp (-c) - Real.exp (-d)) - ε'))
          ≤ β * ((f (c / β) - f 0)
              * ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
                  p.eval u ∂volume) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_of_lt hmass) hgnn) hβpos.le
      _ = β * ((f (c / β) - f 0)
              * ∫ t in Set.Icc c d,
                  Real.exp (-t) * p.eval (Real.exp (-t)) ∂volume) := by
            rw [hwinmass p c d hc]
      _ ≤ β * ∫ t in Set.Icc c d, Real.exp (-t) * p.eval (Real.exp (-t))
              * (f (t / β) - f 0) ∂volume :=
            mul_le_mul_of_nonneg_left
              (hJwin p β c d hβ1 hc hcd.le hpnn hp0) hβpos.le
      _ ≤ β * ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * p.eval (Real.exp (-t))
              * (f (t / β) - f 0) ∂volume :=
            mul_le_mul_of_nonneg_left
              (hJge p β c d hβ1 hc hcd.le hpnn hp0) hβpos.le
      _ = β^2 * ∫ x in Set.Ioi (0:ℝ),
              (Polynomial.X * p).eval (Real.exp (-β * x)) * (f x - f 0)
                ∂volume :=
            hJval p β hβ1
      _ ≤ L * U + δ * ((Real.exp (-c) - Real.exp (-d)) - ε') / 8 := hΨle
    have hm : (0:ℝ) < (Real.exp (-c) - Real.exp (-d)) - ε' := by
      linarith [hε'B, hB]
    have hdpos : (0:ℝ) < d := by rw [hd_def]; linarith
    have hc38 : (3:ℝ) / 8 ≤ c - 1 / 8 := by rw [hc_def]; linarith
    have hm2 : (Real.exp (-c) - Real.exp (-d)) / 2
        ≤ (Real.exp (-c) - Real.exp (-d)) - ε' := by linarith [hε'B, hB]
    have hprod2 : δ * ((Real.exp (-c) - Real.exp (-d)) / 2) * (3 / 8)
        ≤ δ * ((Real.exp (-c) - Real.exp (-d)) - ε') * (c - 1 / 8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm2 hδ.le) hc38 (by norm_num)
        (mul_nonneg hδ.le (le_trans (by linarith [hB]) hm2))
    have hp1 : L * ε' * (d + 1)
        ≤ (δ * (Real.exp (-c) - Real.exp (-d)) / 16) * 3 := by
      nlinarith [hε'L, hLnn, hε'pos.le, hd2, hdpos.le,
        mul_nonneg hε'pos.le hdpos.le, mul_nonneg hε'pos.le hLnn]
    have hmul : L * U + δ * ((Real.exp (-c) - Real.exp (-d)) - ε') / 8
        ≤ (L * d + δ * c) * ((Real.exp (-c) - Real.exp (-d)) - ε') := by
      have hUhi' : L * U ≤ L * (W₀ + ε') :=
        mul_le_mul_of_nonneg_left hUhi hLnn
      have hW₀hi' : L * W₀ ≤ L * (d * (Real.exp (-c) - Real.exp (-d))) :=
        mul_le_mul_of_nonneg_left hW₀hi hLnn
      linarith [hUhi', hW₀hi', hp1, hprod2, mul_nonneg hLnn hε'pos.le]
    have hfin : β * (f (c / β) - f 0) ≤ L * d + δ * c := by
      have hkey' : (β * (f (c / β) - f 0))
          * ((Real.exp (-c) - Real.exp (-d)) - ε')
          ≤ L * U + δ * ((Real.exp (-c) - Real.exp (-d)) - ε') / 8 := by
        simpa [mul_assoc] using hkey
      exact le_of_mul_le_mul_right (le_trans hkey' hmul) hm
    have hquot : (f (c / β) - f 0) / (c / β)
        = β * (f (c / β) - f 0) / c := by
      field_simp [ne_of_gt hc, hβne]
    rw [hquot]
    refine (div_le_iff₀ hc).2 ?_
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hc)]
    exact hfin
  have hHlo : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ B : ℝ, ∀ β : ℝ, B ≤ β →
        L * (1 - 2 * δ) / (1 + 2 * δ) - δ
          ≤ (f ((1 + 2 * δ) / β) - f 0) / ((1 + 2 * δ) / β) := by
    intro δ hδ hδ4
    set c : ℝ := 1 - 2 * δ with hc_def
    set d : ℝ := 1 + 2 * δ with hd_def
    have hc : 0 < c := by rw [hc_def]; linarith
    have hcd : c < d := by rw [hc_def, hd_def]; linarith
    have hd : 0 < d := by rw [hd_def]; linarith
    have hd2 : d ≤ 2 := by rw [hd_def]; linarith
    have hc1 : c ≤ 1 := by rw [hc_def]; linarith [hδ.le]
    have hb1' : Real.exp (-c) < 1 := by
      have h : Real.exp (-c) < Real.exp 0 :=
        Real.exp_lt_exp.2 (by rw [hc_def]; linarith)
      rwa [Real.exp_zero] at h
    have hB : (0:ℝ) < Real.exp (-c) - Real.exp (-d) :=
      sub_pos.2 (Real.exp_lt_exp.2 (by linarith [hcd]))
    have hB1 : Real.exp (-c) - Real.exp (-d) ≤ 1 :=
      le_trans (sub_le_self _ (Real.exp_pos _).le) hb1'.le
    obtain ⟨hW₀lo, hW₀hi⟩ := hW₀bounds c d hc hcd
    set W₀ : ℝ := ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
      (-Real.log u) ∂volume with hW₀_def
    have hW₀pos : 0 < W₀ := lt_of_lt_of_le (mul_pos hc hB) hW₀lo
    set ε' : ℝ := min (W₀ / 2)
      (min ((Real.exp (-c) - Real.exp (-d)) / 2)
        (δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (L + 1)))) with hε'_def
    have hL1 : (0:ℝ) < L + 1 := by linarith [hLnn]
    have hε'pos : 0 < ε' := by
      rw [hε'_def]
      apply lt_min
      · linarith [hW₀pos]
      · apply lt_min
        · linarith [hB]
        · exact div_pos (mul_pos hδ hB) (by positivity)
    have hε'L : ε' * (L + 1) ≤ δ * (Real.exp (-c) - Real.exp (-d)) / 16 := by
      have h1 : ε' ≤ δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (L + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      calc ε' * (L + 1)
          ≤ (δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (L + 1))) * (L + 1) :=
            mul_le_mul_of_nonneg_right h1 hL1.le
      _ = δ * (Real.exp (-c) - Real.exp (-d)) / 16 := by
            field_simp
    obtain ⟨p, hp0, hpnn, hple, hA3, hA4⟩ :=
      Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_approx
        (Real.exp (-d)) (Real.exp (-c)) ε' (Real.exp_pos _)
        (Real.exp_lt_exp.2 (by linarith [hcd])) hb1' hε'pos
    set U : ℝ := ∫ u in Set.Icc 0 1, (-Real.log u) * p.eval u ∂volume
      with hU_def
    have hUabs : |U - W₀| < ε' :=
      hUbound p (Real.exp (-d)) (Real.exp (-c)) ε' (Real.exp_pos _)
        (Real.exp_lt_exp.2 (by linarith [hcd])) hb1'.le hA4
    have hUlo : W₀ - ε' ≤ U := by
      have h := (abs_lt.1 hUabs).1
      linarith
    have hmass : ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
          p.eval u ∂volume
        ≤ (1 + ε') * (Real.exp (-c) - Real.exp (-d)) :=
      hmass_hi p (Real.exp (-d)) (Real.exp (-c)) ε' (Real.exp_pos _)
        (Real.exp_lt_exp.2 (by linarith [hcd])) hb1'.le hple
    obtain ⟨B₁, hB₁⟩ := Metric.tendsto_atTop.1 (hΨU p hp0)
      (δ * (Real.exp (-c) - Real.exp (-d)) / 8)
      (div_pos (mul_pos hδ hB) (by norm_num))
    have hB₃' := Metric.tendsto_atTop.1 hΦX
      (δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (ε' + 1)))
      (div_pos (mul_pos hδ hB) (by linarith [hε'pos]))
    obtain ⟨B₃, hB₃⟩ := hB₃'
    refine ⟨max (max B₁ B₃) β₁, fun β hβ => ?_⟩
    have hβ1 : β₁ ≤ β := le_trans (le_max_right _ _) hβ
    have hβB₁ : B₁ ≤ β :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    have hβB₃ : B₃ ≤ β :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hβpos : 0 < β := lt_of_lt_of_le hβ₁pos hβ1
    have hβne : β ≠ 0 := ne_of_gt hβpos
    have hΨβ := hB₁ β hβB₁
    rw [Real.dist_eq] at hΨβ
    have hΨge : L * U - δ * (Real.exp (-c) - Real.exp (-d)) / 8
        ≤ β^2 * ∫ x in Set.Ioi (0:ℝ),
            (Polynomial.X * p).eval (Real.exp (-β * x)) * (f x - f 0)
              ∂volume := by
      have h := (abs_lt.1 hΨβ).1
      linarith
    have hΦβ := hB₃ β hβB₃
    rw [Real.dist_eq] at hΦβ
    have hΦle : β^2 * ∫ x in Set.Ioi (0:ℝ),
          Real.exp (-β * x) * (f x - f 0) ∂volume
        ≤ L + δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (ε' + 1)) := by
      have h := (abs_lt.1 hΦβ).2
      linarith
    have hεΦ : ε' * (β^2 * ∫ x in Set.Ioi (0:ℝ),
          Real.exp (-β * x) * (f x - f 0) ∂volume)
        ≤ ε' * L + δ * (Real.exp (-c) - Real.exp (-d)) / 16 := by
      have h1 : ε' * (β^2 * ∫ x in Set.Ioi (0:ℝ),
            Real.exp (-β * x) * (f x - f 0) ∂volume)
          ≤ ε' * (L + δ * (Real.exp (-c) - Real.exp (-d))
              / (16 * (ε' + 1))) :=
        mul_le_mul_of_nonneg_left hΦle hε'pos.le
      refine le_trans h1 ?_
      have h2 : ε' * (δ * (Real.exp (-c) - Real.exp (-d))
            / (16 * (ε' + 1)))
          ≤ δ * (Real.exp (-c) - Real.exp (-d)) / 16 := by
        rw [mul_div_assoc', div_le_iff₀ (by
          have := hε'pos
          positivity : (0:ℝ) < 16 * (ε' + 1))]
        nlinarith [mul_le_mul_of_nonneg_right
          (show ε' ≤ ε' + 1 by linarith [hε'pos.le])
          (mul_nonneg hδ.le hB.le), mul_nonneg hδ.le hB.le]
      calc ε' * (L + δ * (Real.exp (-c) - Real.exp (-d)) / (16 * (ε' + 1)))
          = ε' * L + ε' * (δ * (Real.exp (-c) - Real.exp (-d))
              / (16 * (ε' + 1))) := by ring
      _ ≤ ε' * L + δ * (Real.exp (-c) - Real.exp (-d)) / 16 :=
          add_le_add le_rfl h2
    have hg₂nn : 0 ≤ f (d / β) - f 0 := by
      have h1 : (0:ℝ) ≤ d / β := div_nonneg hd.le hβpos.le
      exact sub_nonneg.2 (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h1) h1)
    have hMval : β * ∫ t in Set.Ioi (0:ℝ),
          ε' * (Real.exp (-t) * (f (t / β) - f 0)) ∂volume
        = ε' * (β^2 * ∫ x in Set.Ioi (0:ℝ),
            Real.exp (-β * x) * (f x - f 0) ∂volume) := by
      rw [integral_const_mul, hHval β (lt_of_lt_of_le hβ₁m hβ1)]
      ring
    have hkey : L * U - δ * (Real.exp (-c) - Real.exp (-d)) / 8
          - (ε' * L + δ * (Real.exp (-c) - Real.exp (-d)) / 16)
        ≤ β * (f (d / β) - f 0)
            * ((1 + ε') * (Real.exp (-c) - Real.exp (-d))) := by
      have h1 : β * ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)
              * p.eval (Real.exp (-t)) * (f (t / β) - f 0) ∂volume
          ≤ β * ((f (d / β) - f 0)
              * ((1 + ε') * (Real.exp (-c) - Real.exp (-d))))
            + ε' * (β^2 * ∫ x in Set.Ioi (0:ℝ),
                Real.exp (-β * x) * (f x - f 0) ∂volume) := by
        calc β * ∫ t in Set.Ioi (0:ℝ), Real.exp (-t)
                * p.eval (Real.exp (-t)) * (f (t / β) - f 0) ∂volume
            ≤ β * ((∫ t in Set.Icc c d, Real.exp (-t)
                  * p.eval (Real.exp (-t)) * (f (t / β) - f 0) ∂volume)
                + ∫ t in Set.Ioi (0:ℝ),
                    ε' * (Real.exp (-t) * (f (t / β) - f 0)) ∂volume) :=
              mul_le_mul_of_nonneg_left
                (hJoff p β c d ε' hβ1 hc hcd.le hε'pos.le hpnn hple hp0)
                hβpos.le
        _ = β * ∫ t in Set.Icc c d, Real.exp (-t)
                * p.eval (Real.exp (-t)) * (f (t / β) - f 0) ∂volume
              + β * ∫ t in Set.Ioi (0:ℝ),
                  ε' * (Real.exp (-t) * (f (t / β) - f 0)) ∂volume := by
                ring
        _ ≤ β * ((f (d / β) - f 0)
                * ∫ t in Set.Icc c d,
                    Real.exp (-t) * p.eval (Real.exp (-t)) ∂volume)
              + ε' * (β^2 * ∫ x in Set.Ioi (0:ℝ),
                  Real.exp (-β * x) * (f x - f 0) ∂volume) := by
                rw [hMval]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left
                    (hJwin_hi p β c d hβ1 hc hcd.le hpnn hp0) hβpos.le) le_rfl
        _ = β * ((f (d / β) - f 0)
                * ∫ u in Set.Icc (Real.exp (-d)) (Real.exp (-c)),
                    p.eval u ∂volume)
              + ε' * (β^2 * ∫ x in Set.Ioi (0:ℝ),
                  Real.exp (-β * x) * (f x - f 0) ∂volume) := by
                rw [hwinmass p c d hc]
        _ ≤ β * ((f (d / β) - f 0)
                * ((1 + ε') * (Real.exp (-c) - Real.exp (-d))))
              + ε' * (β^2 * ∫ x in Set.Ioi (0:ℝ),
                  Real.exp (-β * x) * (f x - f 0) ∂volume) :=
            add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmass hg₂nn) hβpos.le) le_rfl
      rw [hJval p β hβ1] at h1
      have h2 : β * ((f (d / β) - f 0)
            * ((1 + ε') * (Real.exp (-c) - Real.exp (-d))))
          = β * (f (d / β) - f 0)
              * ((1 + ε') * (Real.exp (-c) - Real.exp (-d))) := by ring
      linarith [h1, hΨge, hεΦ, h2]
    have hmul : (L * c - δ * d)
          * ((1 + ε') * (Real.exp (-c) - Real.exp (-d)))
        ≤ L * U - δ * (Real.exp (-c) - Real.exp (-d)) / 8
          - (ε' * L + δ * (Real.exp (-c) - Real.exp (-d)) / 16) := by
      have hce : c * (Real.exp (-c) - Real.exp (-d)) ≤ 1 :=
        le_trans (mul_le_mul hc1 hB1 (by positivity) (by norm_num)) (by norm_num)
      have hA : L * (c * (Real.exp (-c) - Real.exp (-d))) ≤ L * W₀ :=
        mul_le_mul_of_nonneg_left hW₀lo hLnn
      have hBq : L * W₀ ≤ L * (U + ε') :=
        mul_le_mul_of_nonneg_left (by linarith [hUlo]) hLnn
      have hC : L * (c * (Real.exp (-c) - Real.exp (-d))) * ε' ≤ L * ε' := by
        linarith [mul_nonneg (mul_nonneg hLnn hε'pos.le)
          (show (0:ℝ) ≤ 1 - c * (Real.exp (-c) - Real.exp (-d)) by
            linarith [hce])]
      have hD : δ * (Real.exp (-c) - Real.exp (-d))
          ≤ δ * (d * ((1 + ε') * (Real.exp (-c) - Real.exp (-d)))) := by
        have h1 : (0:ℝ) ≤ d * (1 + ε') - 1 := by
          linarith [hd, hε'pos.le,
            mul_nonneg (show (0:ℝ) ≤ d - 1 by linarith [hd]) hε'pos.le]
        have h2 : (0:ℝ) ≤ (Real.exp (-c) - Real.exp (-d))
            * (d * (1 + ε') - 1) := mul_nonneg hB.le h1
        have hB2 : (Real.exp (-c) - Real.exp (-d))
            ≤ d * ((1 + ε') * (Real.exp (-c) - Real.exp (-d))) := by
          linarith [h2]
        exact mul_le_mul_of_nonneg_left hB2 hδ.le
      have hE : ε' * L ≤ δ * (Real.exp (-c) - Real.exp (-d)) / 16 :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [hLnn] : L ≤ L + 1)
          hε'pos.le) hε'L
      linarith [hA, hBq, hC, hD, hE, mul_nonneg hδ.le hB.le,
        mul_nonneg hLnn hε'pos.le]
    have hfin : L * c - δ * d ≤ β * (f (d / β) - f 0) := by
      have hpos : (0:ℝ) < (1 + ε') * (Real.exp (-c) - Real.exp (-d)) :=
        mul_pos (by linarith [hε'pos]) hB
      exact le_of_mul_le_mul_right (le_trans hmul hkey) hpos
    have hquot : (f (d / β) - f 0) / (d / β)
        = β * (f (d / β) - f 0) / d := by
      field_simp [ne_of_gt hd, hβne]
    rw [hquot]
    have hform : L * c / d - δ = (L * c - δ * d) / d := by
      field_simp
    rw [hform]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hfin (inv_nonneg.2 hd.le)
  show Filter.Tendsto (fun h : ℝ => (((f h - f 0) / h : ℝ) : EReal))
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (L : EReal))
  rw [EReal.tendsto_coe]
  refine Metric.tendsto_nhdsWithin_nhds.2 (fun ε₀ hε₀ => ?_)
  set δ : ℝ := min (1 / 8) (ε₀ / (4 * L + 2)) with hδ_def
  have hδpos : 0 < δ :=
    lt_min (by norm_num) (div_pos hε₀ (by linarith [hLnn]))
  have hδ8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδε : δ * (4 * L + 1) < ε₀ := by
    have h1 : δ ≤ ε₀ / (4 * L + 2) := min_le_right _ _
    have h2 : (0:ℝ) ≤ 4 * L + 1 := by linarith [hLnn]
    have h3 : (0:ℝ) < 4 * L + 2 := by linarith [hLnn]
    calc δ * (4 * L + 1) ≤ (ε₀ / (4 * L + 2)) * (4 * L + 1) :=
          mul_le_mul_of_nonneg_right h1 h2
    _ < ε₀ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ h3]
          have h4 : ε₀ * (4 * L + 1) < ε₀ * (4 * L + 2) :=
            mul_lt_mul_of_pos_left (by linarith) hε₀
          exact h4
  obtain ⟨B₁, hB₁⟩ := hHup δ hδpos (by linarith)
  obtain ⟨B₂, hB₂⟩ := hHlo δ hδpos (by linarith)
  set B₁' : ℝ := max B₁ 1 with hB₁'_def
  set B₂' : ℝ := max B₂ 1 with hB₂'_def
  have hB₁'pos : 0 < B₁' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hB₂'pos : 0 < B₂' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hcδ : (0:ℝ) < 1 - δ := by linarith
  have hdδ : (0:ℝ) < 1 + 2 * δ := by linarith
  refine ⟨min ((1 - δ) / B₁') ((1 + 2 * δ) / B₂'),
    lt_min (div_pos hcδ hB₁'pos) (div_pos hdδ hB₂'pos), ?_⟩
  intro h hhIoi hh
  have hhpos : 0 < h := hhIoi
  rw [Real.dist_eq, sub_zero, abs_of_pos hhpos] at hh
  have hh1 : h < (1 - δ) / B₁' := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : h < (1 + 2 * δ) / B₂' := lt_of_lt_of_le hh (min_le_right _ _)
  have hβ₁ : B₁ ≤ (1 - δ) / h := by
    have h1 : B₁' < (1 - δ) / h := by
      rw [lt_div_iff₀ hhpos]
      rw [lt_div_iff₀ hB₁'pos] at hh1
      have : B₁' * h = h * B₁' := mul_comm _ _
      linarith [hh1]
    exact le_trans (le_max_left _ _) h1.le
  have hβ₂ : B₂ ≤ (1 + 2 * δ) / h := by
    have h1 : B₂' < (1 + 2 * δ) / h := by
      rw [lt_div_iff₀ hhpos]
      rw [lt_div_iff₀ hB₂'pos] at hh2
      have : B₂' * h = h * B₂' := mul_comm _ _
      linarith [hh2]
    exact le_trans (le_max_left _ _) h1.le
  have hup := hB₁ ((1 - δ) / h) hβ₁
  have hlo := hB₂ ((1 + 2 * δ) / h) hβ₂
  have hrw1 : (1 - δ) / ((1 - δ) / h) = h := by
    field_simp [hhpos.ne', hcδ.ne']
  have hrw2 : (1 + 2 * δ) / ((1 + 2 * δ) / h) = h := by
    field_simp [hhpos.ne', hdδ.ne']
  rw [hrw1] at hup
  rw [hrw2] at hlo
  have hup2 : (f h - f 0) / h < L + ε₀ := by
    have hfac : L * (1 + δ) / (1 - δ) ≤ L + δ * (4 * L) := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - δ)]
      nlinarith [hLnn, hδpos.le, hδ8,
        mul_nonneg (mul_nonneg hLnn hδpos.le)
          (show (0:ℝ) ≤ 1 - 2 * δ by linarith [hδ8])]
    linarith [hup, hfac, hδε]
  have hlo2 : L - ε₀ < (f h - f 0) / h := by
    have hfac : L - δ * (4 * L) ≤ L * (1 - 2 * δ) / (1 + 2 * δ) := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 + 2 * δ)]
      nlinarith [hLnn, hδpos.le, hδ8,
        mul_nonneg hLnn (sq_nonneg δ)]
    linarith [hlo, hfac, hδε]
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith [hlo2], by linarith [hup2]⟩
