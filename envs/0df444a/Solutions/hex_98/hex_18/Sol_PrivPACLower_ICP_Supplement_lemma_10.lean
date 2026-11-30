-- Prove2me | solution 1 for PrivPACLower.ICP.Supplement.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T08:31:42.72076+00:00
-- url     : https://prove2.me/submissions/e3eb6021-bf45-4e4a-9a8b-31feaef127ba

import Mathlib
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
set_option autoImplicit false

private lemma int_sawtooth_sin (k : ℤ) (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * Real.sin ((k : ℝ) * θ) =
      2 * Real.pi / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let F : ℝ → ℝ := fun θ =>
    -(Real.pi - θ) * Real.cos ((k : ℝ) * θ) / (k : ℝ) -
      Real.sin ((k : ℝ) * θ) / (k : ℝ) ^ 2
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F ((Real.pi - θ) * Real.sin ((k : ℝ) * θ)) θ := by
    intro θ _
    have hd_lin : HasDerivAt (fun t : ℝ => -(Real.pi - t)) 1 θ := by
      simpa using ((hasDerivAt_const θ Real.pi).fun_sub (hasDerivAt_id θ)).fun_neg
    have hd_arg : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have hd_cos : HasDerivAt (fun t : ℝ => Real.cos ((k : ℝ) * t))
        (-Real.sin ((k : ℝ) * θ) * (k : ℝ)) θ :=
      (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ hd_arg
    have hd_sin : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t))
        (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
      (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hd_arg
    have hd1 : HasDerivAt (fun t : ℝ => -(Real.pi - t) * Real.cos ((k : ℝ) * t) / (k : ℝ))
        ((1 * Real.cos ((k : ℝ) * θ) + -(Real.pi - θ) * (-Real.sin ((k : ℝ) * θ) * (k : ℝ))) /
          (k : ℝ)) θ :=
      (hd_lin.fun_mul hd_cos).div_const (k : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ) ^ 2)
        ((Real.cos ((k : ℝ) * θ) * (k : ℝ)) / (k : ℝ) ^ 2) θ :=
      hd_sin.div_const ((k : ℝ) ^ 2)
    have hcomb := hd1.fun_sub hd2
    have hval : ((1 * Real.cos ((k : ℝ) * θ) + -(Real.pi - θ) * (-Real.sin ((k : ℝ) * θ) * (k : ℝ))) /
          (k : ℝ)) - (Real.cos ((k : ℝ) * θ) * (k : ℝ)) / (k : ℝ) ^ 2 =
        (Real.pi - θ) * Real.sin ((k : ℝ) * θ) := by
      field_simp [hkR]
      ring
    rwa [hval] at hcomb
  have hcont : Continuous (fun θ : ℝ => (Real.pi - θ) * Real.sin ((k : ℝ) * θ)) :=
    (continuous_const.sub continuous_id).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (2 * Real.pi))]
  have hcos2 : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_int_mul_pi, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hsin2 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi]
  dsimp [F]
  rw [hcos2, hsin2, mul_zero, Real.cos_zero, Real.sin_zero]
  field_simp [hkR]
  ring

private lemma int_cos_two_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) = if k = 0 then 2 * Real.pi else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    let F : ℝ → ℝ := fun θ => Real.sin ((k : ℝ) * θ) / (k : ℝ)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have hd_arg : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have hd := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hd_arg).div_const (k : ℝ)
      have hval : Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ) = Real.cos ((k : ℝ) * θ) := by
        field_simp [hkR]
      rwa [hval] at hd
    have hcont : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (2 * Real.pi))]
    have hsin2 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    dsimp [F]
    rw [hsin2, mul_zero, Real.sin_zero, zero_div, sub_self]

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in a..b, f θ * g θ) ^ 2 ≤
      (∫ θ in a..b, f θ ^ 2) * (∫ θ in a..b, g θ ^ 2) := by
  set A : ℝ := ∫ θ in a..b, f θ ^ 2
  set B : ℝ := ∫ θ in a..b, f θ * g θ
  set C : ℝ := ∫ θ in a..b, g θ ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ θ in a..b, (t * f θ - g θ) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hexp : (fun θ : ℝ => (t * f θ - g θ) ^ 2) =
        fun θ => t ^ 2 * (f θ ^ 2) + (-(2 * t) * (f θ * g θ) + g θ ^ 2) := by
      ext θ; ring
    have hi1 : IntervalIntegrable (fun θ => t ^ 2 * f θ ^ 2) volume a b :=
      (continuous_const.mul (hf.pow 2)).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun θ => -(2 * t) * (f θ * g θ)) volume a b :=
      (continuous_const.mul (hf.mul hg)).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun θ => g θ ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable a b
    rw [hexp, intervalIntegral.integral_add hi1 (hi2.add hi3),
      intervalIntegral.integral_add hi2 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    change 0 ≤ t ^ 2 * A + (-(2 * t) * B + C) at hnn
    linarith
  rcases eq_or_lt_of_le hA0 with hA_zero | hA_pos
  · have hB0 : B = 0 := by
      by_contra hne
      have hlin := hquad ((C + 1) / (2 * B))
      rw [← hA_zero, mul_zero, zero_sub] at hlin
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hne]
      linarith
    rw [hB0, ← hA_zero, zero_pow two_ne_zero, zero_mul]
  · have hmin := hquad (B / A)
    have hmin' : 0 ≤ A * (B / A) ^ 2 - 2 * (B / A) * B + C := by linarith
    have hclear : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hclear] at hmin
    have hdiv : B ^ 2 / A ≤ C := sub_nonneg.mp hmin
    exact (div_le_iff₀ hA_pos).mp hdiv |>.trans_eq (mul_comm C A)

private lemma hilbert_bilinear_le (s : ℕ) (a b : Fin s → ℝ) :
    |∑ i : Fin s, ∑ j : Fin s,
        (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * a i * b j| ≤
      Real.pi * Real.sqrt (∑ i : Fin s, a i ^ 2) * Real.sqrt (∑ j : Fin s, b j ^ 2) := by
  let Ac : ℝ → ℝ := fun θ => ∑ i : Fin s, a i * Real.cos ((i.1 : ℝ) * θ)
  let As : ℝ → ℝ := fun θ => ∑ i : Fin s, a i * Real.sin ((i.1 : ℝ) * θ)
  let Bc : ℝ → ℝ := fun θ => ∑ j : Fin s, b j * Real.cos ((j.1 : ℝ) * θ)
  let Bs : ℝ → ℝ := fun θ => ∑ j : Fin s, b j * Real.sin ((j.1 : ℝ) * θ)
  have hAc_cont : Continuous Ac :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hAs_cont : Continuous As :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hBc_cont : Continuous Bc :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hBs_cont : Continuous Bs :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have htrig_id : ∀ θ : ℝ,
      (∑ i : Fin s, ∑ j : Fin s, a i * b j * Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * θ)) =
        Ac θ * Bs θ - As θ * Bc θ := by
    intro θ
    calc ∑ i : Fin s, ∑ j : Fin s, a i * b j * Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * θ)
        = ∑ i : Fin s, ∑ j : Fin s, a i * b j *
            (Real.sin ((j.1 : ℝ) * θ) * Real.cos ((i.1 : ℝ) * θ) -
              Real.cos ((j.1 : ℝ) * θ) * Real.sin ((i.1 : ℝ) * θ)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [sub_mul, Real.sin_sub]
      _ = ∑ i : Fin s, ∑ j : Fin s,
            ((a i * Real.cos ((i.1 : ℝ) * θ)) * (b j * Real.sin ((j.1 : ℝ) * θ)) -
              (a i * Real.sin ((i.1 : ℝ) * θ)) * (b j * Real.cos ((j.1 : ℝ) * θ))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin s, ∑ j : Fin s, (a i * Real.cos ((i.1 : ℝ) * θ)) * (b j * Real.sin ((j.1 : ℝ) * θ))) -
            (∑ i : Fin s, ∑ j : Fin s, (a i * Real.sin ((i.1 : ℝ) * θ)) * (b j * Real.cos ((j.1 : ℝ) * θ))) := by
          simp_rw [Finset.sum_sub_distrib]
      _ = Ac θ * Bs θ - As θ * Bc θ := by
          congr 1 <;> rw [Finset.sum_mul_sum]
  have hker_int : ∀ i j : Fin s,
      (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * a i * b j =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.pi - θ) * (a i * b j * Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * θ)) := by
    intro i j
    have hmul_const : (fun θ : ℝ => (Real.pi - θ) * (a i * b j * Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * θ))) =
        fun θ => (a i * b j) * ((Real.pi - θ) * Real.sin (((((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ)) * θ)) := by
      ext θ; push_cast; ring
    rw [hmul_const, intervalIntegral.integral_const_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · have hkne : (j.1 : ℤ) - (i.1 : ℤ) ≠ 0 := by
        intro hzero
        apply hij
        ext
        omega
      rw [if_neg hij, int_sawtooth_sin ((j.1 : ℤ) - (i.1 : ℤ)) hkne]
      have hjiR : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := by exact_mod_cast hkne
      have hcast : (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) := by push_cast; ring
      rw [hcast]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      field_simp [h2pi, hjiR]
  have hsum_eq_int :
      (∑ i : Fin s, ∑ j : Fin s,
        (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * a i * b j) =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.pi - θ) * (Ac θ * Bs θ - As θ * Bc θ) := by
    simp_rw [hker_int, ← Finset.mul_sum]
    congr 1
    have hcont_term : ∀ i j : Fin s, Continuous (fun θ : ℝ =>
        (Real.pi - θ) * (a i * b j * Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * θ))) := fun i j =>
      (continuous_const.sub continuous_id).mul
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hinner : ∀ i : Fin s,
        (∑ j : Fin s, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Real.pi - θ) * (a i * b j * Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * θ))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ j : Fin s, (Real.pi - θ) * (a i * b j * Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * θ)) :=
      fun i => (intervalIntegral.integral_finsetSum fun j _ =>
        (hcont_term i j).intervalIntegrable 0 (2 * Real.pi)).symm
    simp_rw [hinner]
    have hcont_row : ∀ i : Fin s, Continuous (fun θ : ℝ =>
        ∑ j : Fin s, (Real.pi - θ) * (a i * b j * Real.sin (((j.1 : ℝ) - (i.1 : ℝ)) * θ))) :=
      fun i => continuous_finsetSum _ fun j _ => hcont_term i j
    rw [← intervalIntegral.integral_finsetSum fun i _ =>
      (hcont_row i).intervalIntegrable 0 (2 * Real.pi)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [htrig_id θ]
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h02pi : (0 : ℝ) ≤ 2 * Real.pi := h2pi_pos.le
  let fa : ℝ → ℝ := fun θ => Real.sqrt (Ac θ ^ 2 + As θ ^ 2)
  let fb : ℝ → ℝ := fun θ => Real.sqrt (Bc θ ^ 2 + Bs θ ^ 2)
  have hfa_cont : Continuous fa := ((hAc_cont.pow 2).add (hAs_cont.pow 2)).sqrt
  have hfb_cont : Continuous fb := ((hBc_cont.pow 2).add (hBs_cont.pow 2)).sqrt
  have hpt_bnd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      |(Real.pi - θ) * (Ac θ * Bs θ - As θ * Bc θ)| ≤ Real.pi * (fa θ * fb θ) := by
    intro θ hθ
    rw [Set.uIcc_of_le h02pi] at hθ
    have hpi_abs : |Real.pi - θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hcs_pt : |Ac θ * Bs θ - As θ * Bc θ| ≤ fa θ * fb θ := by
      have hsq : (Ac θ * Bs θ - As θ * Bc θ) ^ 2 ≤ (fa θ * fb θ) ^ 2 := by
        have hfa2 : fa θ ^ 2 = Ac θ ^ 2 + As θ ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hfb2 : fb θ ^ 2 = Bc θ ^ 2 + Bs θ ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        nlinarith [mul_pow (fa θ) (fb θ) 2, sq_nonneg (Ac θ * Bc θ + As θ * Bs θ)]
      have hnn : 0 ≤ fa θ * fb θ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hnn)
    rw [abs_mul]
    exact mul_le_mul hpi_abs hcs_pt (abs_nonneg _) Real.pi_pos.le
  have hnorm_a : ∫ θ in (0 : ℝ)..(2 * Real.pi), fa θ ^ 2 = 2 * Real.pi * ∑ i : Fin s, a i ^ 2 := by
    have hsq_eq : (fun θ => fa θ ^ 2) = fun θ =>
        ∑ i : Fin s, ∑ i' : Fin s, (a i * a i') * Real.cos (((((i.1 : ℤ) - (i'.1 : ℤ) : ℤ) : ℝ)) * θ) := by
      ext θ
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      dsimp [Ac, As]
      rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [show (((((i.1 : ℤ) - (i'.1 : ℤ) : ℤ) : ℝ)) * θ) = (i.1 : ℝ) * θ - (i'.1 : ℝ) * θ by push_cast; ring,
        Real.cos_sub]
      ring
    rw [hsq_eq]
    have hcont_t : ∀ i i' : Fin s, Continuous (fun θ : ℝ =>
        (a i * a i') * Real.cos (((((i.1 : ℤ) - (i'.1 : ℤ) : ℤ) : ℝ)) * θ)) := fun i i' =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun i' _ => hcont_t i i').intervalIntegrable 0 (2 * Real.pi)]
    have hrow : ∀ i : Fin s,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ i' : Fin s, (a i * a i') * Real.cos (((((i.1 : ℤ) - (i'.1 : ℤ) : ℤ) : ℝ)) * θ)) =
          2 * Real.pi * a i ^ 2 := by
      intro i
      rw [intervalIntegral.integral_finsetSum fun i' _ => (hcont_t i i').intervalIntegrable 0 (2 * Real.pi)]
      have hterm : ∀ i' : Fin s,
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (a i * a i') * Real.cos (((((i.1 : ℤ) - (i'.1 : ℤ) : ℤ) : ℝ)) * θ)) =
            if i' = i then 2 * Real.pi * a i ^ 2 else 0 := by
        intro i'
        rw [intervalIntegral.integral_const_mul, int_cos_two_pi]
        by_cases h : i' = i
        · subst h; simp; ring
        · have hne : (i.1 : ℤ) - (i'.1 : ℤ) ≠ 0 := by
            intro hz; apply h; ext; omega
          simp [h, hne]
      rw [Finset.sum_congr rfl fun i' _ => hterm i', Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    simp_rw [hrow, Finset.mul_sum]
  have hnorm_b : ∫ θ in (0 : ℝ)..(2 * Real.pi), fb θ ^ 2 = 2 * Real.pi * ∑ j : Fin s, b j ^ 2 := by
    have hsq_eq : (fun θ => fb θ ^ 2) = fun θ =>
        ∑ j : Fin s, ∑ j' : Fin s, (b j * b j') * Real.cos (((((j.1 : ℤ) - (j'.1 : ℤ) : ℤ) : ℝ)) * θ) := by
      ext θ
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      dsimp [Bc, Bs]
      rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [show (((((j.1 : ℤ) - (j'.1 : ℤ) : ℤ) : ℝ)) * θ) = (j.1 : ℝ) * θ - (j'.1 : ℝ) * θ by push_cast; ring,
        Real.cos_sub]
      ring
    rw [hsq_eq]
    have hcont_t : ∀ j j' : Fin s, Continuous (fun θ : ℝ =>
        (b j * b j') * Real.cos (((((j.1 : ℤ) - (j'.1 : ℤ) : ℤ) : ℝ)) * θ)) := fun j j' =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (continuous_finsetSum _ fun j' _ => hcont_t j j').intervalIntegrable 0 (2 * Real.pi)]
    have hrow : ∀ j : Fin s,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ j' : Fin s, (b j * b j') * Real.cos (((((j.1 : ℤ) - (j'.1 : ℤ) : ℤ) : ℝ)) * θ)) =
          2 * Real.pi * b j ^ 2 := by
      intro j
      rw [intervalIntegral.integral_finsetSum fun j' _ => (hcont_t j j').intervalIntegrable 0 (2 * Real.pi)]
      have hterm : ∀ j' : Fin s,
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (b j * b j') * Real.cos (((((j.1 : ℤ) - (j'.1 : ℤ) : ℤ) : ℝ)) * θ)) =
            if j' = j then 2 * Real.pi * b j ^ 2 else 0 := by
        intro j'
        rw [intervalIntegral.integral_const_mul, int_cos_two_pi]
        by_cases h : j' = j
        · subst h; simp; ring
        · have hne : (j.1 : ℤ) - (j'.1 : ℤ) ≠ 0 := by
            intro hz; apply h; ext; omega
          simp [h, hne]
      rw [Finset.sum_congr rfl fun i' _ => hterm i', Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    simp_rw [hrow, Finset.mul_sum]
  have hint_prod_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), fa θ * fb θ ≤
      (2 * Real.pi) * Real.sqrt (∑ i : Fin s, a i ^ 2) * Real.sqrt (∑ j : Fin s, b j ^ 2) := by
    have hcs := intervalIntegral_cauchy_schwarz h02pi hfa_cont hfb_cont
    rw [hnorm_a, hnorm_b] at hcs
    have hfa_nonneg : 0 ≤ ∑ i : Fin s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hfb_nonneg : 0 ≤ ∑ j : Fin s, b j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hrhs_sq : ((2 * Real.pi) * Real.sqrt (∑ i : Fin s, a i ^ 2) * Real.sqrt (∑ j : Fin s, b j ^ 2)) ^ 2 =
        (2 * Real.pi * ∑ i : Fin s, a i ^ 2) * (2 * Real.pi * ∑ j : Fin s, b j ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hfa_nonneg, Real.sq_sqrt hfb_nonneg]
      ring
    rw [← hrhs_sq] at hcs
    have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), fa θ * fb θ :=
      intervalIntegral.integral_nonneg h02pi fun θ _ =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ (2 * Real.pi) * Real.sqrt (∑ i : Fin s, a i ^ 2) * Real.sqrt (∑ j : Fin s, b j ^ 2) :=
      mul_nonneg (mul_nonneg h02pi (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    nlinarith
  have hcont_main : Continuous (fun θ : ℝ => (Real.pi - θ) * (Ac θ * Bs θ - As θ * Bc θ)) :=
    (continuous_const.sub continuous_id).mul ((hAc_cont.mul hBs_cont).sub (hAs_cont.mul hBc_cont))
  have hmono : ∫ θ in (0 : ℝ)..(2 * Real.pi), |(Real.pi - θ) * (Ac θ * Bs θ - As θ * Bc θ)| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.pi * (fa θ * fb θ) :=
    intervalIntegral.integral_mono_on h02pi (hcont_main.abs.intervalIntegrable 0 (2 * Real.pi))
      ((continuous_const.mul (hfa_cont.mul hfb_cont)).intervalIntegrable 0 (2 * Real.pi))
      (fun θ hθ => hpt_bnd θ (Set.uIcc_of_le h02pi ▸ hθ))
  rw [intervalIntegral.integral_const_mul] at hmono
  have habs_int : |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (Ac θ * Bs θ - As θ * Bc θ)| ≤
      Real.pi * ((2 * Real.pi) * Real.sqrt (∑ i : Fin s, a i ^ 2) * Real.sqrt (∑ j : Fin s, b j ^ 2)) :=
    (intervalIntegral.abs_integral_le_integral_abs h02pi).trans
      (hmono.trans (mul_le_mul_of_nonneg_left hint_prod_le Real.pi_pos.le))
  rw [hsum_eq_int, abs_mul, abs_of_pos (one_div_pos.mpr h2pi_pos)]
  calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) * (Ac θ * Bs θ - As θ * Bc θ)|
      ≤ (1 / (2 * Real.pi)) * (Real.pi * ((2 * Real.pi) * Real.sqrt (∑ i : Fin s, a i ^ 2) *
          Real.sqrt (∑ j : Fin s, b j ^ 2))) :=
        mul_le_mul_of_nonneg_left habs_int (one_div_nonneg.mpr h02pi)
    _ = Real.pi * Real.sqrt (∑ i : Fin s, a i ^ 2) * Real.sqrt (∑ j : Fin s, b j ^ 2) := by
        field_simp [h2pi_pos.ne']

private lemma harmonic_sum_ge_log (s : ℕ) :
    Real.log (s : ℝ) ≤ ∑ k ∈ Finset.Icc 1 s, (1 : ℝ) / (k : ℝ) := by
  have hstrong : ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hdiv_pos : 0 < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm2_pos hm1_pos
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hm2_pos.ne' hm1_pos.ne'] at h1
      have hsimp : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
        have hm1_ne' : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hm1_ne']; ring
      rw [hsimp] at h1
      calc Real.log ((m + 1 + 1 : ℕ) : ℝ)
          = Real.log ((m + 2 : ℕ) : ℝ) := rfl
        _ = Real.log ((m + 1 : ℕ) : ℝ) + (Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)) + 1 / ((m + 1 : ℕ) : ℝ) :=
            add_le_add ih h1
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Real.log_zero]
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hs_le : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (Real.log_le_log hs_pos hs_le).trans (hstrong s)

private lemma pair_harmonic_eq (s : ℕ) :
    ∑ i : Fin s, ∑ j : Fin s, (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0) =
      (s : ℝ) * (∑ k ∈ Finset.Icc 1 s, (1 : ℝ) / (k : ℝ)) - (s : ℝ) := by
  induction s with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0)) =
        (∑ i : Fin n, ∑ j : Fin n,
          (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0)) +
          ∑ i : Fin n, (1 : ℝ) / ((n : ℝ) - (i.1 : ℝ)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (n + 1),
          (if Fin.last n < j then (1 : ℝ) / ((j.1 : ℝ) - ((Fin.last n).1 : ℝ)) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => if_neg ?_
        exact not_lt_of_ge (Fin.le_last j)
      rw [hlast, add_zero]
      have hrow : ∀ i : Fin n,
          (∑ j : Fin (n + 1), (if i.castSucc < j then (1 : ℝ) / ((j.1 : ℝ) - (i.castSucc.1 : ℝ)) else 0)) =
            (∑ j : Fin n, (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0)) +
              (1 : ℝ) / ((n : ℝ) - (i.1 : ℝ)) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        have hlt_last : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
        rw [if_pos hlt_last]
        refine congrArg₂ (· + ·) ?_ rfl
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Fin.castSucc_lt_castSucc_iff]
      simp_rw [hrow, Finset.sum_add_distrib]
    have hrev : (∑ i : Fin n, (1 : ℝ) / ((n : ℝ) - (i.1 : ℝ))) =
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
      have hbij : ∀ i : Fin n, (1 : ℝ) / ((n : ℝ) - (i.1 : ℝ)) =
          (1 : ℝ) / (((n - i.1 : ℕ) : ℝ)) := fun i => by
        congr 1
        have hi : i.1 ≤ n := Nat.le_of_lt i.2
        rw [Nat.cast_sub hi]
      simp_rw [hbij]
      refine Finset.sum_bij (fun i _ => n - i.1) ?_ ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_Icc]
        omega
      · intro i₁ _ i₂ _ heq
        ext; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨⟨n - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro i _; rfl
    rw [hsplit, ih, hrev, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn1_ne]
    ring

theorem solution {Ω : Type*} [Fintype Ω] (s : ℕ) (P : Fin s → Ω → ℝ)
    (hPnn : ∀ i ω, 0 ≤ P i ω) (hPsum : ∀ i, ∑ ω, P i ω = 1) (ε δ Γ : ℝ)
    (hcomp : ∀ (i : Fin s) (E : Finset Ω),
      ∑ ω ∈ E, P i ω ≤ Real.exp ε * ∑ ω ∈ E, P ⟨0, i.pos⟩ ω + δ)
    (v : Fin s → Ω → ℝ) (hv : ∀ i ω, 0 ≤ v i ω ∧ v i ω ≤ 1) (hΓ : δ < Γ)
    (hgap : ∀ i j : Fin s, i < j → Γ ≤ ∑ ω, P i ω * v j ω - ∑ ω, P j ω * v i ω) :
    (s : ℝ) ≤ Real.exp (1 + Real.pi * Real.exp (ε / 2) / (Γ - δ)) := by
  classical
  have hGd_pos : 0 < Γ - δ := sub_pos.mpr hΓ
  have hexp_nonneg : 0 ≤ 1 + Real.pi * Real.exp (ε / 2) / (Γ - δ) := by positivity
  by_cases hs1 : s ≤ 1
  · have hs_le1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
    exact hs_le1.trans (Real.one_le_exp hexp_nonneg)
  · have hs_ge2 : 2 ≤ s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    let Q : Fin s → Ω → ℝ := fun i ω => min (P i ω) (Real.exp ε * P ⟨0, i.pos⟩ ω)
    have hQnn : ∀ i ω, 0 ≤ Q i ω := fun i ω =>
      le_min (hPnn i ω) (mul_nonneg (Real.exp_pos _).le (hPnn _ ω))
    have hQ_le_P : ∀ i ω, Q i ω ≤ P i ω := fun i ω => min_le_left _ _
    have hQ_le_cap : ∀ i ω, Q i ω ≤ Real.exp ε * P ⟨0, i.pos⟩ ω := fun i ω => min_le_right _ _
    have hdiff_sum : ∀ i : Fin s, ∑ ω : Ω, (P i ω - Q i ω) ≤ δ := by
      intro i
      let E : Finset Ω := Finset.univ.filter fun ω => Real.exp ε * P ⟨0, i.pos⟩ ω < P i ω
      have hsub_eq : ∑ ω : Ω, (P i ω - Q i ω) =
          (∑ ω ∈ E, P i ω) - Real.exp ε * ∑ ω ∈ E, P ⟨0, i.pos⟩ ω := by
        have hterm : ∀ ω : Ω, P i ω - Q i ω =
            if ω ∈ E then P i ω - Real.exp ε * P ⟨0, i.pos⟩ ω else 0 := by
          intro ω
          by_cases hω : Real.exp ε * P ⟨0, i.pos⟩ ω < P i ω
          · have hmem : ω ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hω⟩
            rw [if_pos hmem]; dsimp [Q]; rw [min_eq_right hω.le]
          · have hnot : ω ∉ E := by simp [E, hω]
            have hle : P i ω ≤ Real.exp ε * P ⟨0, i.pos⟩ ω := le_of_not_gt hω
            rw [if_neg hnot]; dsimp [Q]; rw [min_eq_left hle, sub_self]
        simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hsub_eq]
      linarith [hcomp i E]
    have hQ_gap : ∀ i j : Fin s, i < j →
        Γ - δ ≤ ∑ ω : Ω, (Q i ω * v j ω - Q j ω * v i ω) := by
      intro i j hij
      have h1 := hgap i j hij
      have h2 : ∑ ω : Ω, (P i ω - Q i ω) * v j ω ≤ δ := by
        calc ∑ ω : Ω, (P i ω - Q i ω) * v j ω
            ≤ ∑ ω : Ω, (P i ω - Q i ω) * 1 := by
              refine Finset.sum_le_sum fun ω _ => ?_
              exact mul_le_mul_of_nonneg_left (hv j ω).2 (sub_nonneg.mpr (hQ_le_P i ω))
          _ = ∑ ω : Ω, (P i ω - Q i ω) := by simp
          _ ≤ δ := hdiff_sum i
      have h3 : 0 ≤ ∑ ω : Ω, (P j ω - Q j ω) * v i ω :=
        Finset.sum_nonneg fun ω _ => mul_nonneg (sub_nonneg.mpr (hQ_le_P j ω)) (hv i ω).1
      have hid : ∑ ω : Ω, (Q i ω * v j ω - Q j ω * v i ω) =
          (∑ ω : Ω, P i ω * v j ω - ∑ ω : Ω, P j ω * v i ω) -
            (∑ ω : Ω, (P i ω - Q i ω) * v j ω) + (∑ ω : Ω, (P j ω - Q j ω) * v i ω) := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      linarith
    have hLHS_ge : (Γ - δ) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ)) ≤
        ∑ i : Fin s, ∑ j : Fin s,
          (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0) *
            ∑ ω : Ω, (Q i ω * v j ω - Q j ω * v i ω) := by
      have hsum_ij : (Γ - δ) * (∑ i : Fin s, ∑ j : Fin s,
            (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0)) ≤
          ∑ i : Fin s, ∑ j : Fin s,
            (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0) *
              ∑ ω : Ω, (Q i ω * v j ω - Q j ω * v i ω) := by
        have hL : (Γ - δ) * (∑ i : Fin s, ∑ j : Fin s,
              (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0)) =
            ∑ i : Fin s, ∑ j : Fin s,
              (Γ - δ) * (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0) := by
          simp_rw [Finset.mul_sum]
        rw [hL]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i < j
        · rw [if_pos hij]
          have hwt : 0 ≤ (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) := by
            have hji : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
            exact one_div_nonneg.mpr (sub_nonneg.mpr hji.le)
          calc (Γ - δ) * ((1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)))
              = (1 / ((j.1 : ℝ) - (i.1 : ℝ))) * (Γ - δ) := mul_comm _ _
            _ ≤ (1 / ((j.1 : ℝ) - (i.1 : ℝ))) * ∑ ω : Ω, (Q i ω * v j ω - Q j ω * v i ω) :=
                mul_le_mul_of_nonneg_left (hQ_gap i j hij) hwt
        · simp [hij]
      have hharm : (s : ℝ) * Real.log (s : ℝ) - (s : ℝ) ≤
          ∑ i : Fin s, ∑ j : Fin s,
            (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0) := by
        rw [pair_harmonic_eq]
        have hhl := harmonic_sum_ge_log s
        linarith [mul_le_mul_of_nonneg_left hhl hs_pos.le]
      exact (mul_le_mul_of_nonneg_left hharm hGd_pos.le).trans hsum_ij
    have hRHS_eq :
        (∑ i : Fin s, ∑ j : Fin s,
          (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0) *
            ∑ ω : Ω, (Q i ω * v j ω - Q j ω * v i ω)) =
        ∑ ω : Ω, ∑ i : Fin s, ∑ j : Fin s,
          (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * Q i ω * v j ω := by
      simp_rw [Finset.mul_sum]
      have hswap_ω : ∀ f : Fin s → Fin s → Ω → ℝ,
          (∑ i : Fin s, ∑ j : Fin s, ∑ ω : Ω, f i j ω) =
            ∑ ω : Ω, ∑ i : Fin s, ∑ j : Fin s, f i j ω := by
        intro f
        have h1 : (∑ i : Fin s, ∑ j : Fin s, ∑ ω : Ω, f i j ω) =
            ∑ i : Fin s, ∑ ω : Ω, ∑ j : Fin s, f i j ω :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [h1, Finset.sum_comm]
      rw [hswap_ω (fun i j ω =>
        (if i < j then (1 : ℝ) / ((j.1 : ℝ) - (i.1 : ℝ)) else 0) * (Q i ω * v j ω - Q j ω * v i ω))]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hsplit_ij :
          (∑ i : Fin s, ∑ j : Fin s,
            (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * Q i ω * v j ω) =
          (∑ i : Fin s, ∑ j : Fin s,
            if i < j then (1 / ((j.1 : ℝ) - (i.1 : ℝ))) * Q i ω * v j ω else 0) +
          (∑ i : Fin s, ∑ j : Fin s,
            if j < i then (1 / ((j.1 : ℝ) - (i.1 : ℝ))) * Q i ω * v j ω else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i j with hij | rfl | hij
        · have hne : i ≠ j := ne_of_lt hij
          have hnot : ¬ j < i := not_lt_of_gt hij
          simp [hne, hij, hnot]
        · simp
        · have hne : i ≠ j := ne_of_gt hij
          have hnot : ¬ i < j := not_lt_of_gt hij
          simp [hne, hij, hnot]
      rw [hsplit_ij]
      conv_rhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · rw [if_pos hij, if_pos hij, if_pos hij]
        have hneg : (1 : ℝ) / ((i.1 : ℝ) - (j.1 : ℝ)) = -(1 / ((j.1 : ℝ) - (i.1 : ℝ))) := by
          rw [← neg_sub (j.1 : ℝ) (i.1 : ℝ), div_neg]
        rw [hneg]
        ring
      · simp [hij]
    have hRHS_le :
        (∑ ω : Ω, ∑ i : Fin s, ∑ j : Fin s,
          (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * Q i ω * v j ω) ≤
          Real.pi * Real.exp (ε / 2) * (s : ℝ) := by
      have hterm_ω : ∀ ω : Ω,
          (∑ i : Fin s, ∑ j : Fin s,
            (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * Q i ω * v j ω) ≤
            Real.pi * Real.sqrt (Real.exp ε * (s : ℝ)) *
              (Real.sqrt (P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω) *
                Real.sqrt (∑ i : Fin s, Q i ω)) := by
        intro ω
        have hbil := (le_abs_self _).trans (hilbert_bilinear_le s (fun i => Q i ω) (fun j => v j ω))
        have hv_sq : ∑ j : Fin s, v j ω ^ 2 ≤ (s : ℝ) := by
          calc ∑ j : Fin s, v j ω ^ 2 ≤ ∑ _j : Fin s, (1 : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hv01 := hv j ω
                nlinarith
            _ = (s : ℝ) := by simp
        have hQ_sq : ∑ i : Fin s, Q i ω ^ 2 ≤
            (Real.exp ε * P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω) * ∑ i : Fin s, Q i ω := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hq1 : Q i ω ≤ Real.exp ε * P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω := by
            simpa using hQ_le_cap i ω
          have hq0 : 0 ≤ Q i ω := hQnn i ω
          calc Q i ω ^ 2 = Q i ω * Q i ω := by ring
            _ ≤ (Real.exp ε * P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω) * Q i ω :=
                mul_le_mul_of_nonneg_right hq1 hq0
        have hsqrt_v : Real.sqrt (∑ j : Fin s, v j ω ^ 2) ≤ Real.sqrt (s : ℝ) :=
          Real.sqrt_le_sqrt hv_sq
        have hsqrt_Q : Real.sqrt (∑ i : Fin s, Q i ω ^ 2) ≤
            Real.sqrt (Real.exp ε) *
              Real.sqrt (P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω) *
              Real.sqrt (∑ i : Fin s, Q i ω) := by
          have h1 := Real.sqrt_le_sqrt hQ_sq
          rw [Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le (hPnn _ ω)),
            Real.sqrt_mul (Real.exp_pos _).le] at h1
          exact h1
        have hmul_sq : Real.sqrt (Real.exp ε * (s : ℝ)) = Real.sqrt (Real.exp ε) * Real.sqrt (s : ℝ) :=
          Real.sqrt_mul (Real.exp_pos _).le (s : ℝ)
        calc (∑ i : Fin s, ∑ j : Fin s,
              (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * Q i ω * v j ω)
            ≤ Real.pi * Real.sqrt (∑ i : Fin s, Q i ω ^ 2) * Real.sqrt (∑ j : Fin s, v j ω ^ 2) := hbil
          _ ≤ Real.pi * (Real.sqrt (Real.exp ε) *
                Real.sqrt (P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω) *
                Real.sqrt (∑ i : Fin s, Q i ω)) * Real.sqrt (s : ℝ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_Q Real.pi_pos.le) hsqrt_v
                (Real.sqrt_nonneg _) (mul_nonneg Real.pi_pos.le (by positivity))
          _ = Real.pi * Real.sqrt (Real.exp ε * (s : ℝ)) *
                (Real.sqrt (P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω) *
                  Real.sqrt (∑ i : Fin s, Q i ω)) := by
              rw [hmul_sq]; ring
      have hcs_omega :
          (∑ ω : Ω, Real.sqrt (P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω) *
              Real.sqrt (∑ i : Fin s, Q i ω)) ≤ Real.sqrt (s : ℝ) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
          (fun ω => Real.sqrt (P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω))
          (fun ω => Real.sqrt (∑ i : Fin s, Q i ω))
        have hP0_sum : (∑ ω : Ω, (Real.sqrt (P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω)) ^ 2) = 1 := by
          have hsq : ∀ ω : Ω, (Real.sqrt (P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω)) ^ 2 =
              P ⟨0, Nat.lt_of_lt_of_le (by omega) hs_ge2⟩ ω := fun ω =>
            Real.sq_sqrt (hPnn _ ω)
          simp_rw [hsq, hPsum]
        have hQ_tot : (∑ ω : Ω, (Real.sqrt (∑ i : Fin s, Q i ω)) ^ 2) ≤ (s : ℝ) := by
          have hsq : ∀ ω : Ω, (Real.sqrt (∑ i : Fin s, Q i ω)) ^ 2 = ∑ i : Fin s, Q i ω := fun ω =>
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => hQnn i ω)
          simp_rw [hsq]
          rw [Finset.sum_comm]
          calc ∑ i : Fin s, ∑ ω : Ω, Q i ω ≤ ∑ i : Fin s, ∑ ω : Ω, P i ω :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ω _ => hQ_le_P i ω
            _ = ∑ _i : Fin s, (1 : ℝ) := by simp_rw [hPsum]
            _ = (s : ℝ) := by simp
        rw [hP0_sum, one_mul] at hcs
        exact Real.le_sqrt_of_sq_le (hcs.trans hQ_tot)
      have hsum_ω := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hterm_ω ω
      rw [← Finset.mul_sum] at hsum_ω
      have hpref_nn : 0 ≤ Real.pi * Real.sqrt (Real.exp ε * (s : ℝ)) := by positivity
      have htot := hsum_ω.trans (mul_le_mul_of_nonneg_left hcs_omega hpref_nn)
      have hsqrt_exp : Real.sqrt (Real.exp ε) = Real.exp (ε / 2) := by
        rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
        congr 1; ring
      have hsq_s : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
      calc (∑ ω : Ω, ∑ i : Fin s, ∑ j : Fin s,
            (if i = j then (0 : ℝ) else 1 / ((j.1 : ℝ) - (i.1 : ℝ))) * Q i ω * v j ω)
          ≤ Real.pi * Real.sqrt (Real.exp ε * (s : ℝ)) * Real.sqrt (s : ℝ) := htot
        _ = Real.pi * Real.sqrt (Real.exp ε) * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) := by
            rw [Real.sqrt_mul (Real.exp_pos _).le]; ring
        _ = Real.pi * Real.exp (ε / 2) * (s : ℝ) := by rw [hsqrt_exp, hsq_s]
    have hcomb : (Γ - δ) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ)) ≤
        Real.pi * Real.exp (ε / 2) * (s : ℝ) :=
      hLHS_ge.trans (hRHS_eq ▸ hRHS_le)
    have hlog_sub : Real.log (s : ℝ) - 1 ≤ Real.pi * Real.exp (ε / 2) / (Γ - δ) := by
      have hfactor : (Γ - δ) * (s : ℝ) * (Real.log (s : ℝ) - 1) ≤
          (Γ - δ) * (s : ℝ) * (Real.pi * Real.exp (ε / 2) / (Γ - δ)) := by
        calc (Γ - δ) * (s : ℝ) * (Real.log (s : ℝ) - 1)
            = (Γ - δ) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ)) := by ring
          _ ≤ Real.pi * Real.exp (ε / 2) * (s : ℝ) := hcomb
          _ = (Γ - δ) * (s : ℝ) * (Real.pi * Real.exp (ε / 2) / (Γ - δ)) := by
              field_simp [hGd_pos.ne']
      exact le_of_mul_le_mul_left hfactor (mul_pos hGd_pos hs_pos)
    have hlog_le : Real.log (s : ℝ) ≤ 1 + Real.pi * Real.exp (ε / 2) / (Γ - δ) := by linarith
    have hexp_log := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hs_pos] at hexp_log
